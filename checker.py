#!/usr/bin/env python3
"""Daily job watcher: reads each company's careers page, finds NEW roles in
sales / sales engineering / product, and emails a digest. Never hides failures.

    python checker.py                      # full run (emails if SMTP_* set)
    python checker.py --only "Google,Red Hat" --no-email --no-state   # test
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import html
import json
import multiprocessing
import os
import re
import smtplib
import ssl
import time
from concurrent.futures import ProcessPoolExecutor, ThreadPoolExecutor
from dataclasses import dataclass, field
from datetime import date
from email.message import EmailMessage
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlencode, urlparse, urlunparse, parse_qsl

import requests

ROOT = Path(__file__).parent
STATE_FILE = ROOT / "state" / "seen.json"
OUT_DIR = ROOT / "output"
DEBUG_DIR = ROOT / "debug"
UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/124.0 Safari/537.36")
TIMEOUT = 30
MAX_PAGES = 8
LOW_COUNT = 5        # a browser-read company with this few listings is probably not fully read
STATE_VERSION = 3    # bump to force a fresh first scan

SG_RX = r"singapore|\bsgp\b|\bsg\b"
JP_RX = r"japan|\bjpn\b|tokyo|osaka|yokohama|nagoya|fukuoka|kyoto|kobe|sapporo|日本|東京|大阪"
UK_RX = (r"united kingdom|\bu\.?k\.?\b|\bgbr\b|great britain|england|scotland|wales|northern ireland"
         r"|\b(?:london|manchester|edinburgh|glasgow|cardiff|belfast|bristol|leeds|birmingham)\b"
         r"(?!,?\s*(?:on|ontario|al|ky|oh|nh|ct|ms|nc|va|tn|tx|ma|canada|usa|us)\b)")
COUNTRY_RX = {"Singapore": re.compile(SG_RX, re.I), "Japan": re.compile(JP_RX, re.I), "UK": re.compile(UK_RX, re.I)}
LOC = re.compile("|".join(f"(?:{x})" for x in (SG_RX, JP_RX, UK_RX)), re.I)   # any of the 3 countries you can work in
SG = LOC   # older name for the same thing


def country_of(text) -> str:
    """'Singapore' | 'Japan' | 'UK' | '' for a location string."""
    return next((c for c, rx in COUNTRY_RX.items() if rx.search(text or "")), "")


SG_IDS = ("80938777cac5440fab50d729f9634969",)  # Workday's Singapore country id


# ───────────────────────── data ─────────────────────────
@dataclass
class Job:
    id: str
    title: str
    url: str
    location: str = ""
    posted: str = ""
    early: bool = False  # the source link itself is an early-career filter
    loc_status: str = "confirmed"   # confirmed | probable | unconfirmed | unknown (needs checking) | rejected
    link_filtered: bool = False     # the link was already filtered to Singapore
    desc: str = ""                  # job description text, when we could get it
    detail_url: str = ""            # JSON endpoint for the description (Workday)
    tier: str = ""                  # fit | likely | mixed | unclear | stretch | senior
    exp_note: str = ""              # why: "asks 1-2 yrs", "no years stated · graduate", ...
    country: str = ""               # Singapore | Japan | UK
    cues: int = 0                   # how many early-career phrases the description used
    unprocessed: bool = False       # ran out of time/cap before this job could be read


@dataclass
class Fetch:
    raw: int = 0                                   # listings read, before any filtering
    jobs: list = field(default_factory=list)       # Singapore-eligible listings
    error: str = ""
    via: str = ""
    pending: int = 0                               # jobs not yet read (time budget / cap)


@dataclass
class Result:
    name: str
    url: str
    status: str = "ok"          # ok | problem | skipped
    reason: str = ""
    via: str = ""
    raw: int = 0
    matched: int = 0
    new: list = field(default_factory=list)        # [(Job, tag)]
    baseline: list = field(default_factory=list)   # first-ever scan of this company
    warn: str = ""              # read OK, but looks incomplete


# ───────────────────────── keyword filter ─────────────────────────
def _rx(words):
    if not words:
        return re.compile(r"(?!x)x")        # matches nothing
    return re.compile(r"(?<![a-z0-9])(?:" + "|".join(re.escape(w) for w in words) + r")(?![a-z0-9])", re.I)


def load_keywords():
    kw = json.loads((ROOT / "keywords.json").read_text(encoding="utf-8"))
    out = {k: _rx(kw.get(f"{k}_keywords", [])) for k in ("role", "early", "senior", "exclude", "early_exclude")}
    out["exp"] = kw.get("experience", {"max_years": 2, "positive_phrases": [], "negative_phrases": []})
    return out


def clean_title(t: str) -> str:
    """'ID: 16400Enterprise Account Executive' -> 'Enterprise Account Executive'"""
    return re.sub(r"^ID:\s*\S*?(?<=[0-9a-z])(?=[A-Z][a-z])", "", t).strip()


def screen(job: Job, kw):
    """What the title says: 'early' (any function) | 'role' (sales/SE/product) | 'maybe' (needs the
    description to decide) | 'senior' (Director etc., only kept for target roles) | None."""
    t = job.title
    role = bool(kw["role"].search(t)) and not kw["exclude"].search(t)
    early = (job.early or bool(kw["early"].search(t))) and not kw["early_exclude"].search(t)
    if kw["senior"].search(t) and not job.early:   # Director, Principal, Head of, Snr, Senior Manager...
        return "senior" if role else None
    if early:
        return "early"                              # intern / graduate / entry / associate / executive: ALL functions
    if role:
        return "role"                               # plain "Senior ..." is NOT demoted: many are 1-2 yr roles
    return "maybe"


# ───────────────────────── platform detection ─────────────────────────
def detect(url: str) -> str:
    u = urlparse(url)
    h, p = u.netloc.lower(), u.path
    if "linkedin.com" in h:
        return "skip"
    if h.endswith("myworkdayjobs.com"):
        return "workday"
    if h in ("job-boards.greenhouse.io", "boards.greenhouse.io"):
        return "greenhouse"
    if h == "jobs.lever.co":
        return "lever"
    if h == "jobs.ashbyhq.com":
        return "ashby"
    if h.endswith("amazon.jobs"):
        return "amazon"
    if h.endswith("oraclecloud.com") and "/CandidateExperience/" in p:
        return "oracle"
    return "browser"


def url_sg_filtered(url: str) -> bool:
    u = unquote(url)
    return bool(SG.search(u)) or any(i in u for i in SG_IDS)


def url_early_filtered(url: str) -> bool:
    return bool(re.search(r"target_level=early|seniority=graduate", url, re.I))


def clean_url(url: str) -> str:
    """Drop a non-zero start/offset so a page-2 link is read from the top."""
    u = urlparse(url)
    q = [(k, v) for k, v in parse_qsl(u.query, keep_blank_values=True)
         if not (k in ("start", "offset") and v not in ("", "0"))]
    return urlunparse(u._replace(query=urlencode(q)))


# ───────────────────────── API fetchers (exact data, rarely break) ─────────────────────────
def _get(url, **kw):
    r = requests.get(url, headers={"User-Agent": UA, "Accept": "application/json"}, timeout=TIMEOUT, **kw)
    r.raise_for_status()
    return r.json()


WD_FACETS = {"locationCountry", "locations", "Location_Country", "Business_Area", "jobFamilyGroup"}


def _wd_post(api, facets, text, offset, limit):
    r = requests.post(api, timeout=TIMEOUT, headers={"User-Agent": UA, "Accept": "application/json"},
                      json={"appliedFacets": facets, "limit": limit, "offset": offset, "searchText": text})
    r.raise_for_status()
    return r.json()


def _wd_country_ids(d):
    """Find the ids of the Singapore / Japan / UK entries in a Workday response's country filter."""
    found, name = [], ""

    def walk(x, param=None):
        nonlocal name
        if isinstance(x, dict):
            p = x.get("facetParameter", param)
            if p in ("locationCountry", "Location_Country") and "id" in x and "descriptor" in x \
                    and LOC.search(str(x["descriptor"])):
                found.append(x["id"])
                name = p
            for v in x.values():
                walk(v, p)
        elif isinstance(x, list):
            for v in x:
                walk(v, param)

    walk(d.get("facets", []))
    return name, found


def fetch_workday(url: str) -> Fetch:
    u = urlparse(url)
    tenant = u.netloc.split(".")[0]
    parts = [x for x in u.path.split("/") if x]
    if parts and re.fullmatch(r"[a-z]{2}-[A-Z]{2}", parts[0]):
        parts = parts[1:]
    site = parts[0]
    base = f"https://{u.netloc}"
    api = f"{base}/wday/cxs/{tenant}/{site}/jobs"
    d0 = _wd_post(api, {}, "", 0, 1)                      # learn this company's country filter ids
    pname, ids = _wd_country_ids(d0)
    passes = [({pname: ids}, "")] if ids else [({}, t) for t in ("Singapore", "Japan", "United Kingdom")]
    jobs, done, raw = [], set(), 0
    for facets, text in passes:
        offset, total = 0, None
        while offset < 1000:
            d = _wd_post(api, facets, text, offset, 20)
            total = d.get("total", 0) if total is None else total
            posts = d.get("jobPostings", [])
            if not posts:
                break
            for p in posts:
                path = p["externalPath"]
                if path in done:
                    continue
                done.add(path)
                loc = p.get("locationsText", "")
                if ids or country_of(loc):
                    status = "confirmed"
                elif re.match(r"\d+ locations?", loc, re.I):
                    status = "unknown"                    # several offices: check the job page
                else:
                    continue
                jobs.append(Job(path, p["title"], f"{base}/{site}{path}", loc, p.get("postedOn", ""),
                                loc_status=status, country=country_of(loc),
                                detail_url=f"{base}/wday/cxs/{tenant}/{site}{path}"))
            offset += 20
            if offset >= total:
                break
    return Fetch(max(len(done), d0.get("total", 0)), jobs, via="workday-api")


def fetch_greenhouse(url: str) -> Fetch:
    board = [s for s in urlparse(url).path.split("/") if s][0]
    data = _get(f"https://boards-api.greenhouse.io/v1/boards/{board}/jobs", params={"content": "true"}).get("jobs", [])
    jobs = []
    for j in data:
        loc = (j.get("location") or {}).get("name", "")
        if SG.search(loc):
            jobs.append(Job(str(j["id"]), j["title"], j["absolute_url"], loc, country=country_of(loc),
                            desc=html_to_text(html.unescape(j.get("content") or ""))))
    return Fetch(len(data), jobs, via="greenhouse-api")


def fetch_lever(url: str) -> Fetch:
    co = [s for s in urlparse(url).path.split("/") if s][0]
    try:
        data = _get(f"https://api.lever.co/v0/postings/{co}?mode=json")
    except Exception:
        data = _get(f"https://api.eu.lever.co/v0/postings/{co}?mode=json")
    jobs = []
    for j in data:
        loc = (j.get("categories") or {}).get("location", "") or ""
        if SG.search(loc):
            extra = "\n".join(html_to_text((l.get("text") or "") + "\n" + (l.get("content") or ""))
                              for l in j.get("lists") or [])
            jobs.append(Job(j["id"], j["text"], j["hostedUrl"], loc, country=country_of(loc),
                            desc=f"{j.get('descriptionPlain') or ''}\n{extra}\n{j.get('additionalPlain') or ''}"))
    return Fetch(len(data), jobs, via="lever-api")


def fetch_ashby(url: str) -> Fetch:
    org = [s for s in urlparse(url).path.split("/") if s][0]
    data = _get(f"https://api.ashbyhq.com/posting-api/job-board/{org}").get("jobs", [])
    jobs = []
    for j in data:
        locs = [j.get("location", "")] + [x.get("location", "") for x in j.get("secondaryLocations", []) or []]
        if any(SG.search(l or "") for l in locs):
            jobs.append(Job(j["id"], j["title"], j["jobUrl"], "; ".join(l for l in locs if l),
                            country=country_of(" ".join(l for l in locs if l)),
                            desc=j.get("descriptionPlain") or html_to_text(j.get("descriptionHtml") or "")))
    return Fetch(len(data), jobs, via="ashby-api")


def fetch_amazon(url: str) -> Fetch:
    jobs, raw = [], 0
    for off in range(0, 2000, 100):
        batch = _get("https://www.amazon.jobs/en/search.json",
                     params=[("normalized_country_code[]", c) for c in ("SGP", "JPN", "GBR")]
                     + [("sort", "recent"), ("result_limit", 100), ("offset", off)]).get("jobs", [])
        if not batch:
            break
        for j in batch:
            raw += 1
            loc = f"{j.get('normalized_location', '')} {j.get('location', '')}"
            c = country_of(loc)
            if c:
                jobs.append(Job(str(j.get("id_icims") or j["id"]), j["title"],
                                "https://www.amazon.jobs" + j["job_path"],
                                j.get("normalized_location", ""), j.get("posted_date", ""), country=c,
                                desc=html_to_text(f"{j.get('description') or ''}<br>BASIC QUALIFICATIONS<br>"
                                                  f"{j.get('basic_qualifications') or ''}<br>PREFERRED QUALIFICATIONS<br>"
                                                  f"{j.get('preferred_qualifications') or ''}")))
        if len(batch) < 100:
            break
    return Fetch(raw, jobs, via="amazon-api")


def fetch_oracle(url: str) -> Fetch:
    u = urlparse(url)
    site = re.search(r"/sites/([^/]+)", u.path).group(1)
    jobs, raw, offset = [], 0, 0
    while offset < 2000:      # no location filter: read the whole board, keep Singapore / Japan / UK
        finder = f"findReqs;siteNumber={site},limit=25,offset={offset},sortBy=POSTING_DATES_DESC"
        d = _get(f"https://{u.netloc}/hcmRestApi/resources/latest/recruitingCEJobRequisitions",
                 params={"onlyData": "true", "expand": "requisitionList.secondaryLocations", "finder": finder})
        items = d.get("items", [])
        reqs = items[0].get("requisitionList", []) if items else []
        if not reqs:
            break
        for x in reqs:
            raw += 1
            loc = x.get("PrimaryLocation", "")
            if country_of(loc):
                jobs.append(Job(str(x["Id"]), x["Title"],
                                f"https://{u.netloc}/hcmUI/CandidateExperience/en/sites/{site}/job/{x['Id']}",
                                loc, x.get("PostedDate", ""), country=country_of(loc)))
        offset += 25
    return Fetch(raw, jobs, via="oracle-api")


API = {"workday": fetch_workday, "greenhouse": fetch_greenhouse, "lever": fetch_lever,
       "ashby": fetch_ashby, "amazon": fetch_amazon, "oracle": fetch_oracle}


def api_fetch(row) -> Fetch:
    plat = detect(row["url"])
    try:
        return API[plat](row["url"])
    except Exception as e:  # any failure falls through to the browser
        return Fetch(error=f"{plat} API: {type(e).__name__}: {str(e)[:120]}", via=f"{plat}-api")


# ───────────────────────── headless browser (opens the page, runs the JavaScript, reads it) ─────────────────────────
EXTRACT_JS = r"""
() => {
  const STOP = /^(home|jobs?|careers?|search( jobs)?|sign in|log ?in|apply( now)?|learn more|read more|view( all)?( jobs| openings| roles)?|see all.*|next|previous|back|share|saved jobs|job alerts|recommended jobs|students|how we hire|how we work|your career|help|privacy|terms|contact( us)?|about( us)?|cookie.*|manage cookies|open positions|all jobs)$/i;
  const ATS = /(myworkdayjobs|greenhouse\.io|lever\.co|ashbyhq|icims|smartrecruiters|jobvite|oraclecloud|taleo|successfactors|workable|breezy|bamboohr)/i;
  const JOBPATH = /(job|career|position|opening|vacanc|requisition|posting|role|opportunit|apply|details|gh_jid|\/o\/)/i;
  const here = location.pathname.replace(/\/+$/, '');
  const seen = new Map();
  for (const a of document.querySelectorAll('a[href]')) {
    let u; try { u = new URL(a.href, location.href); } catch (e) { continue; }
    if (!/^https?:$/.test(u.protocol)) continue;
    const path = u.pathname + u.search;
    if (!(JOBPATH.test(path) || ATS.test(u.hostname))) continue;
    const hasId = /\d{3,}/.test(path);
    const deeper = u.pathname.startsWith(here + '/') && u.pathname.split('/').length > here.split('/').length;
    if (!(hasId || deeper)) continue;
    let box = a.closest('li, article, tr, [role="listitem"], [class*="job" i], [class*="result" i], [class*="card" i], [class*="position" i], [class*="opening" i]');
    if (!box || box.innerText.length > 900) {
      box = a;
      while (box.parentElement && box.innerText.trim().length < 60) box = box.parentElement;
    }
    let text = box.innerText.replace(/\s+/g, ' ').trim();
    const small = text.length <= 900;
    if (!small) text = (a.innerText || a.getAttribute('aria-label') || '').replace(/\s+/g, ' ').trim();
    let title = '';
    if (small) { const h = box.querySelector('h1,h2,h3,h4,h5,[class*="title" i]'); if (h) title = h.innerText.trim(); }
    if (!title || STOP.test(title)) title = (a.innerText || a.getAttribute('aria-label') || '').trim();
    title = title.split('\n')[0].trim();
    if (STOP.test(title) || title.length < 4 || title.length > 160) continue;
    u.hash = '';
    for (const k of [...u.searchParams.keys()]) if (/^(utm_|src$|source$|gh_src|lever-)/i.test(k)) u.searchParams.delete(k);
    const key = u.toString();
    if (!seen.has(key)) seen.set(key, {url: key, title: title, text: text.slice(0, 300)});
  }
  return [...seen.values()];
}
"""

NEXT_SELECTORS = ['a[rel="next"]', '[aria-label*="next" i]', 'button:has-text("Load more")',
                  'button:has-text("Show more")', 'a:has-text("Load more")',
                  'a:has-text("Next")', 'button:has-text("Next")']


def _settle(page, ms=12000):
    try:
        page.wait_for_load_state("networkidle", timeout=ms)
    except Exception:
        pass


def _dismiss_cookies(page):
    try:
        page.get_by_role("button", name=re.compile(r"^(accept|agree|allow all|got it|i agree|accept all)", re.I)
                         ).first.click(timeout=1500)
    except Exception:
        pass


def _click_next(page) -> bool:
    for sel in NEXT_SELECTORS:
        try:
            loc = page.locator(sel).first
            if loc.count() and loc.is_visible() and loc.is_enabled():
                loc.click(timeout=4000)
                _settle(page, 8000)
                page.wait_for_timeout(800)
                return True
        except Exception:
            continue
    return False


def _dump_debug(page, name):
    try:
        DEBUG_DIR.mkdir(exist_ok=True)
        slug = re.sub(r"\W+", "_", name)
        (DEBUG_DIR / f"{slug}.html").write_text(page.content()[:400000], encoding="utf-8")
        page.screenshot(path=str(DEBUG_DIR / f"{slug}.png"))
    except Exception:
        pass


def browse(page, url: str) -> Fetch:
    page.goto(url, wait_until="domcontentloaded", timeout=45000)
    _settle(page)
    _dismiss_cookies(page)
    found: dict = {}
    for i in range(MAX_PAGES):
        for _ in range(2):
            page.evaluate("window.scrollTo(0, document.body.scrollHeight)")
            page.wait_for_timeout(700)
        before = len(found)
        for fr in page.frames:  # job lists are often inside an embedded frame
            try:
                for j in fr.evaluate(EXTRACT_JS):
                    found.setdefault(j["url"], j)
            except Exception:
                pass
        if i > 0 and len(found) == before:
            break
        if not _click_next(page):
            break
    sg, early = url_sg_filtered(url), url_early_filtered(url)
    jobs = []
    for j in found.values():
        text = j["text"]
        # A link that says "Singapore" is NOT trusted (many sites ignore it). Only a card that
        # shows Singapore is confirmed; the rest get their own page checked later.
        ok = bool(SG.search(text))
        jobs.append(Job(j["url"], clean_title(j["title"]), j["url"], country_of(text) if ok else "",
                        early=early, loc_status="confirmed" if ok else "unknown", link_filtered=sg,
                        country=country_of(text) if ok else ""))
    return Fetch(len(found), jobs, via="browser")


def country_variants(url: str):
    """The same search link pointed at Japan and the UK, when the link's own filter says Singapore.
    Safe even if a site ignores it: every job is location-checked afterwards."""
    if not re.search(r"singapore", unquote(url), re.I) and not re.search(r"=(SGP|SG)(&|$)", url):
        return []
    sp = "%20" if "%20" in url else "+" if "+" in url else "%20"
    out = []
    for label, name, c2, c3 in (("jp", "Japan", "JP", "JPN"), ("uk", "United Kingdom", "GB", "GBR")):
        v = re.sub(r"singapore-SGP", f"{name.lower().replace(' ', '-')}-{c3}", url, flags=re.I)
        v = re.sub(r"singapore", name.replace(" ", sp), v, flags=re.I)
        v = re.sub(r"(?<==)SGP(?=&|$)", c3, v)
        v = re.sub(r"(?<==)SG(?=&|$)", c2, v)
        if v != url:
            out.append((label, v))
    return out


def _browser_chunk(args):
    tasks, deadline = args
    out = {}
    try:
        from playwright.sync_api import sync_playwright
    except ImportError:
        return {k: Fetch(error="Playwright not installed", via="browser") for k, _ in tasks}
    with sync_playwright() as p:
        browser = p.chromium.launch(args=["--disable-blink-features=AutomationControlled"])
        for key, url in tasks:
            if deadline and time.time() > deadline:
                out[key] = Fetch(error="not reached today (time budget used up)", via="browser")
                continue
            ctx = browser.new_context(user_agent=UA, locale="en-SG", timezone_id="Asia/Singapore",
                                      viewport={"width": 1366, "height": 900})
            page = ctx.new_page()
            try:
                out[key] = browse(page, clean_url(url))
                if out[key].raw <= LOW_COUNT:
                    _dump_debug(page, key)
            except Exception as e:
                out[key] = Fetch(error=f"{type(e).__name__}: {str(e)[:140]}", via="browser")
                _dump_debug(page, key)
            finally:
                ctx.close()
            print(f"  [browser] {key}: {out[key].raw} read" + (f" ERROR {out[key].error}" if out[key].error else ""), flush=True)
        browser.close()
    return out


def run_browser_batch(items, procs=3, deadline=None) -> dict:
    """items: [(key, url)]. Several browsers in parallel; anything not started before the deadline is reported."""
    if not items:
        return {}
    procs = max(1, min(procs, len(items)))
    if procs == 1:
        return _browser_chunk((items, deadline))
    out = {}
    with ProcessPoolExecutor(max_workers=procs, mp_context=multiprocessing.get_context("spawn")) as ex:
        for part in ex.map(_browser_chunk, [(items[i::procs], deadline) for i in range(procs)]):
            out.update(part)
    return out


# ───────────────────────── location verification ─────────────────────────
def _h(x: str) -> str:
    """Short fingerprint, so the memory file stays small."""
    return hashlib.md5(x.encode("utf-8")).hexdigest()[:10]


def location_verdict(page_html: str) -> str:
    """'yes' | 'no' | 'unknown' from a job's own page. Leans towards 'yes' so a real
    Singapore role is never dropped: only a full page that never mentions Singapore is a 'no'."""
    for m in re.finditer(r'<script[^>]+application/ld\+json[^>]*>(.*?)</script>', page_html, re.S | re.I):
        try:
            data = json.loads(m.group(1))
        except Exception:
            continue
        for d in (data if isinstance(data, list) else [data]):
            if isinstance(d, dict) and d.get("@type") == "JobPosting" and d.get("jobLocation"):
                blob = json.dumps(d["jobLocation"]) + json.dumps(d.get("applicantLocationRequirements", ""))
                return "yes" if SG.search(blob) else "no"
    text = re.sub(r"(?is)<(script|style|noscript)[^>]*>.*?</\1>", " ", page_html)
    text = re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", " ", text)))
    if len(text) < 1500:          # an empty JavaScript shell tells us nothing
        return "unknown"
    if LOC.search(text[:2500]):   # the job header
        return "yes"
    return "unknown" if LOC.search(text) else "no"   # only mentioned deep in the page (footer offices?): unsure


def html_to_text(h: str) -> str:
    """HTML -> plain text, one line per bullet/paragraph."""
    h = re.sub(r"(?is)<(script|style|noscript)[^>]*>.*?</\1>", " ", h)
    h = re.sub(r"(?i)<br\s*/?>|</(p|div|li|ul|ol|h[1-6]|tr|section)>", "\n", h)
    h = re.sub(r"(?i)<li[^>]*>", "\n- ", h)
    t = html.unescape(re.sub(r"<[^>]+>", " ", h))
    t = re.sub(r"[ \t\r\f\v]+", " ", t)
    return re.sub(r"\n\s*\n+", "\n", t).strip()


# ───────────────────────── experience reading ─────────────────────────
WORDNUM = {"one": 1, "two": 2, "three": 3, "four": 4, "five": 5, "six": 6, "seven": 7, "eight": 8, "nine": 9, "ten": 10}
_N = r"(\d{1,2}|one|two|three|four|five|six|seven|eight|nine|ten)"
YEARS_RX = re.compile(r"(?:(less than|under|up to|no more than|maximum of)\s+)?" + _N + r"(?:\s*\(\d+\))?"
                      r"(?:\s*(?:-|–|—|to)\s*" + _N + r")?\s*(?:\+|\s*or more|\s*plus)?\s*(?:years?|yrs?)\b", re.I)
STRONG_EARLY = re.compile(r"(?<![a-z0-9])(intern|interns|internship|graduate|graduates|new grad|trainee|apprentice|apprenticeship|"
                          r"entry[- ]level|junior|jr|campus|early career|新卒|インターン)(?![a-z0-9])", re.I)
PREF_HEAD = re.compile(r"preferred|nice to have|bonus|great to have|what will make you|desirable", re.I)
REQ_HEAD = re.compile(r"basic qualifications|minimum qualifications|qualifications|requirements|required|what you.ll need|"
                      r"what you bring|about you|must have|who you are|you have", re.I)
PREF_CUE = re.compile(r"prefer|nice to have|\ba plus\b|bonus|ideally|desirable|advantage", re.I)
PREF_START = re.compile(r"^\s*(preferred|ideally|a plus|bonus|nice to have)", re.I)
ZERO_RX = re.compile(r"\bno (?:prior |previous |relevant |sales |work |professional )*experience\b(?: (?:is )?(?:needed|required|necessary))?"
                     r"|experience (?:is )?not (?:required|necessary|needed)|without (?:any )?(?:prior )?experience|未経験|経験不問|新卒"
                     r"|\bfresh(?:ly)? grad|recent grad|new grad", re.I)


@dataclass
class Analysis:
    req: list = field(default_factory=list)    # required experience mentions [(low, high)]
    pref: list = field(default_factory=list)   # "preferred / nice to have" mentions
    pos: list = field(default_factory=list)    # early-career wording found
    neg: list = field(default_factory=list)    # experienced-hire wording found
    zero: bool = False                         # says no experience needed
    has_text: bool = False


def _to_int(x: str) -> int:
    return int(x) if x.isdigit() else WORDNUM[x.lower()]


def _mentions(line: str):
    """Years-of-experience figures in one line -> [(low, high, position)]. Ignores 'a company with 25 years of history'."""
    low, out = line.lower(), []
    for m in YEARS_RX.finditer(line):
        ctx = low[max(0, m.start() - 70): m.end() + 70]
        if "experience" not in ctx and "exp." not in ctx:
            continue
        if re.search(r"founded|history|anniversary|celebrat|years old|warranty|probation", ctx):
            continue
        a = _to_int(m.group(2))
        b = _to_int(m.group(3)) if m.group(3) else a
        out.append((0, a, m.start()) if m.group(1) else (a, max(a, b), m.start()))   # 'up to 2 years' = 0..2
    for m in re.finditer(r"(\d{1,2})\s*年\s*以上|(\d{1,2})\s*年(?:程度)?の?(?:実務)?経験", line):   # Japanese: 3年以上の経験
        if "経験" in line[max(0, m.start() - 40): m.end() + 40]:
            a = int(m.group(1) or m.group(2))
            out.append((a, a, m.start()))
    return out


def analyze_experience(text: str, cfg: dict) -> Analysis:
    an = Analysis(has_text=len(text) >= 300)
    if not text:
        return an
    mode = "req"
    for raw in text.split("\n"):
        line = raw.strip(" -•\t")
        if not line:
            continue
        if len(line) < 80 and not re.search(r"\d", line):          # a section heading
            if PREF_HEAD.search(line):
                mode = "pref"
            elif REQ_HEAD.search(line):
                mode = "req"
        clauses = [(m.start(), m.end(), m.group()) for m in re.finditer(r"[^;,]+", line)]
        for lo, hi, pos in _mentions(line):
            i = next((k for k, (s0, e0, _) in enumerate(clauses) if s0 <= pos < e0), 0)
            is_pref = (mode == "pref" or bool(clauses and PREF_CUE.search(clauses[i][2])) or
                       (i + 1 < len(clauses) and len(clauses[i + 1][2]) < 30 and bool(PREF_START.match(clauses[i + 1][2]))))
            (an.pref if is_pref else an.req).append((lo, hi))
    low = text.lower()
    an.pos = [p for p in cfg.get("positive_phrases", []) if p in low]
    an.neg = [p for p in cfg.get("negative_phrases", []) if p in low]
    an.zero = bool(ZERO_RX.search(low))
    return an


def _yrs(pairs) -> str:
    txt = ", ".join(sorted({f"{lo}" if lo == hi else f"{lo}–{hi}" for lo, hi in pairs}))
    return txt + (" yr" if txt == "1" else " yrs")


def experience_tier(job: Job, title_tag, an: Analysis, kw) -> tuple:
    """Lean inclusive: only an explicit requirement above the limit pushes a role down."""
    maxy = kw["exp"].get("max_years", 2)
    title_early = title_tag == "early"
    if an.req:
        lows = [lo for lo, _ in an.req]
        if max(lows) <= maxy:
            return "fit", f"asks {_yrs(an.req)}"
        if min(lows) <= maxy:
            return "mixed", f"asks {_yrs(an.req)}: the lower figure is within reach"
        return "stretch", f"asks {_yrs(an.req)}"
    if an.zero:
        return "fit", "says no experience needed"
    strong_title = job.early or bool(STRONG_EARLY.search(job.title))      # intern / graduate / trainee...
    if len(an.neg) >= 2 and not an.pos and not strong_title:               # weak title signal ('executive') loses to the wording
        return "stretch", "no years stated, but wording suggests an experienced hire (" + ", ".join(an.neg[:2]) + ")"
    if title_early or an.pos:
        why = (["early-career title"] if title_early else []) + (["wording: " + ", ".join(an.pos[:2])] if an.pos else [])
        return "likely", "no years stated · " + " · ".join(why)
    if title_tag == "senior":
        return "senior", ""
    if len(an.neg) >= 2:
        return "stretch", "no years stated, but wording suggests an experienced hire (" + ", ".join(an.neg[:2]) + ")"
    note = "no years stated" if an.has_text else "description not readable here, so experience unknown"
    if an.pref:
        note += f" · prefers {_yrs(an.pref)}"
    return "unclear", note


def assess(job: Job, kw) -> None:
    an = analyze_experience(job.desc, kw["exp"]) if job.desc else Analysis()
    job.tier, job.exp_note = experience_tier(job, screen(job, kw), an, kw)
    job.cues = len(an.pos)


# ───────────────────────── reading each job's own page ─────────────────────────
def inspect_job(job: Job):
    """Open the job's own page -> (location verdict, description text)."""
    try:
        if job.detail_url:                               # Workday: JSON detail endpoint
            r = requests.get(job.detail_url, headers={"User-Agent": UA, "Accept": "application/json"}, timeout=15)
            if r.status_code != 200:
                return "unknown", ""
            d = r.json().get("jobPostingInfo", {})
            locs = " ".join([d.get("location") or ""] + [str(x) for x in (d.get("additionalLocations") or [])])
            return ("yes" if SG.search(locs) else "no" if locs.strip() else "unknown"), html_to_text(d.get("jobDescription") or "")
        r = requests.get(job.url, headers={"User-Agent": UA, "Accept-Language": "en"}, timeout=15)
        if r.status_code != 200:
            return "unknown", ""
        text = html_to_text(r.text)
        return location_verdict(r.text), (text if len(text) >= 1500 else "")   # a blank JavaScript shell has no text
    except Exception:
        return "unknown", ""


def verify_locations(fetches, state, kw, cap=500, workers=12, deadline=None):
    """For every NEW job worth a look: confirm the country and read the description for experience.
    Stops starting new pages once the time budget is used up; those jobs are picked up on the next run."""
    state.setdefault("rejected", {})
    ready, need = [], []
    for name, f in fetches.items():
        seen = state["seen"].get(name, {})
        rej = set(state["rejected"].get(name, []))
        chk = set(state.get("checked", {}).get(name, []))
        n = 0
        for j in f.jobs:
            h = _h(j.id)
            if h in rej:
                j.loc_status = "rejected"
            elif j.id in seen or h in chk or screen(j, kw) is None:
                continue
            elif j.loc_status == "unknown" or not j.desc:
                if n < cap:
                    need.append((name, j))
                    n += 1
                else:
                    j.unprocessed = True
                    f.pending += 1
            else:
                ready.append((name, j))
    step = workers * 6
    for i in range(0, len(need), step):
        if deadline and time.time() > deadline:
            for name, j in need[i:]:
                j.unprocessed = True
                fetches[name].pending += 1
            need = need[:i]
            break
        batch = need[i:i + step]
        with ThreadPoolExecutor(workers) as ex:
            out = list(ex.map(lambda t: inspect_job(t[1]), batch))
        for (name, j), (verdict, text) in zip(batch, out):
            if text and not j.desc:
                j.desc = text
            if j.loc_status == "unknown":
                if verdict == "yes":
                    j.loc_status = "confirmed"
                    j.country = j.country or country_of(text[:2500])
                elif verdict == "no":
                    j.loc_status = "rejected"
                    state["rejected"].setdefault(name, []).append(_h(j.id))
    for _, j in ready + need:
        if j.loc_status != "rejected":
            assess(j, kw)
    for f in fetches.values():
        for j in f.jobs:
            if j.loc_status == "unknown" and not j.unprocessed:   # could not check: trust a filtered link, else flag
                j.loc_status = "probable" if j.link_filtered else "unconfirmed"
        f.jobs = [j for j in f.jobs if j.loc_status != "rejected"]
    pend = sum(f.pending for f in fetches.values())
    print(f"  opened {len(need)} job pages (country + experience); read {sum(1 for _, j in ready + need if j.desc)} "
          f"descriptions" + (f"; {pend} jobs left for the next run (time budget)" if pend else ""))


# ───────────────────────── state + evaluation ─────────────────────────
def load_state():
    s = json.loads(STATE_FILE.read_text(encoding="utf-8")) if STATE_FILE.exists() else {}
    s.setdefault("seen", {})
    s.setdefault("health", {})
    s.setdefault("rejected", {})
    s.setdefault("checked", {})
    s.setdefault("partial", {})
    if s.get("version") != STATE_VERSION:      # older, less accurate scans: start the first scan afresh
        s["seen"], s["rejected"], s["checked"], s["partial"], s["version"] = {}, {}, {}, {}, STATE_VERSION
    return s


def save_state(state):
    STATE_FILE.parent.mkdir(exist_ok=True)
    STATE_FILE.write_text(json.dumps(state, indent=1, sort_keys=True), encoding="utf-8")


ORDER = {"fit": 0, "likely": 1, "mixed": 2, "unclear": 3, "stretch": 4, "senior": 5}
TIERS = list(ORDER)


def evaluate(name, url, f: Fetch, state, kw, today) -> Result:
    res = Result(name, url, via=f.via, raw=f.raw)
    h = state["health"].setdefault(name, {"raw": 0, "fails": 0, "last_ok": None})
    problem = ""
    if f.error:
        problem = f"Could not read it ({f.error})"
    elif f.raw == 0:
        problem = "Read the page but found 0 listings" + (f" (last good read: {h['raw']})" if h["raw"] else "")
    elif h["raw"] >= 10 and f.raw < 0.3 * h["raw"]:
        problem = f"Only {f.raw} listings read vs about {h['raw']} last time, so part of the list may be missing"
    if problem:
        h["fails"] += 1
        res.status, res.reason = "problem", problem + (f" [failing {h['fails']} runs in a row]" if h["fails"] > 1 else "")
        return res

    h.update(raw=f.raw, fails=0, last_ok=today)
    state.setdefault("checked", {})
    state.setdefault("partial", {})
    seen_before = state["seen"].get(name, {})
    legacy = {"early": "likely", "role": "unclear", "senior": "senior"}
    matches, looked_at = [], []
    for j in f.jobs:
        if j.unprocessed:
            continue
        kind = screen(j, kw)
        if kind is None:
            continue
        if kind == "maybe":                      # title says nothing: only the description can qualify it
            if not j.tier:
                if j.id in seen_before:
                    matches.append((j, "unclear"))
            elif j.tier in ("fit", "mixed") or (j.tier == "likely" and j.cues >= 2):
                matches.append((j, j.tier))
            else:
                looked_at.append(j.id)           # read it, not for you: don't re-read it tomorrow
            continue
        matches.append((j, j.tier or legacy[kind]))
    matches.sort(key=lambda m: (ORDER[m[1]], m[0].title.lower()))
    res.matched = len(matches)
    if f.via == "browser" and f.raw <= LOW_COUNT:
        res.warn = (f"Only {f.raw} listing(s) read, which looks too low. The list is probably incomplete, "
                    "or a stray link was read instead of the job list")
    first_scan = name not in state["seen"] or bool(state["partial"].get(name))
    seen = state["seen"].setdefault(name, {})
    if first_scan:
        res.baseline = matches
    else:
        res.new = [m for m in matches if m[0].id not in seen]
    for j, _ in matches:
        seen.setdefault(j.id, {"t": j.title, "d": today})
    chk = state["checked"].setdefault(name, [])
    have = set(chk)
    for i in looked_at:
        if _h(i) not in have:
            chk.append(_h(i))
            have.add(_h(i))
    if f.pending:
        state["partial"][name] = True
    else:
        state["partial"].pop(name, None)
    return res


# ───────────────────────── digest ─────────────────────────
TAG_LABEL = {
    "fit": "✅ Asks for 0–2 years, or says entry level",
    "likely": "⭐ Early-career wording, no years stated",
    "mixed": "🟡 Mixed: the minimum is within reach, but higher figures appear too",
    "unclear": "Experience not stated",
    "stretch": "Probably needs 3+ years (shown in case)",
    "senior": "Probably senior by title (Director, Principal, Head of…)",
}

HTML_HEAD = """<html><head><meta charset=utf-8><style>
body{font:14px/1.45 -apple-system,Segoe UI,Arial,sans-serif;color:#1d1d1f;max-width:760px;margin:0 auto;padding:16px}
h1{font-size:20px}h2{font-size:16px;margin:26px 0 6px;border-bottom:1px solid #ddd;padding-bottom:4px}
table{border-collapse:collapse;width:100%}td{padding:6px 8px;border-bottom:1px solid #eee;vertical-align:top}
td.c{width:140px;font-weight:600}.m{color:#777;font-size:12px}a{color:#0b57d0}
.warn{background:#fff4e5;border-left:4px solid #e8890c;padding:8px 12px;margin:8px 0}
.ban{background:#eef3ff;border-left:4px solid #0b57d0;padding:8px 12px}</style></head><body>"""


def _split(results):
    """-> new (location OK), new (location unconfirmed), first-scan, needs-a-look, clean OK"""
    new = [(r, j, t) for r in results for j, t in r.new]
    return (
        [x for x in new if x[1].loc_status != "unconfirmed"],
        [x for x in new if x[1].loc_status == "unconfirmed"],
        [(r, j, t) for r in results for j, t in r.baseline],
        [r for r in results if r.status != "ok" or r.warn],
        [r for r in results if r.status == "ok" and not r.warn],
    )


def _why(r) -> str:
    return r.reason or r.warn


def _headline(new, unconf, probs, oks) -> str:
    extra = f" (+{len(unconf)} with unconfirmed location)" if unconf else ""
    return f"{len(new)} new roles{extra} · {len(oks)} companies read OK · {len(probs)} need a manual look"


def render_html(results, today, banner="") -> str:
    e = html.escape
    new, unconf, base, probs, oks = _split(results)

    def table(rows):
        out = ["<table>"]
        for r, j, t in sorted(rows, key=lambda x: (ORDER[x[2]], x[0].name.lower(), x[1].title.lower())):
            extra = " · ".join(x for x in (j.location or j.country, j.exp_note) if x)
            loc = f"<br><span class=m>{e(extra)}</span>" if extra else ""
            out.append(f"<tr><td class=c>{e(r.name)}</td><td><a href='{e(j.url)}'>{e(j.title)}</a>{loc}</td></tr>")
        return "".join(out) + "</table>"

    parts = [HTML_HEAD]
    if banner:
        parts.append(f"<div class=ban>{banner}</div>")
    parts.append(f"<h1>Job watcher: {e(today)}</h1><p>{e(_headline(new, unconf, probs, oks))}</p>")
    parts.append("<h2>New roles</h2>")
    if new:
        for tag in TIERS:
            rows = [x for x in new if x[2] == tag]
            if rows:
                parts.append(f"<p><b>{TAG_LABEL[tag]}</b> ({len(rows)})</p>{table(rows)}")
    else:
        parts.append("<p>Nothing new at the companies that were read successfully.</p>")
    if unconf:
        parts.append("<h2>New, but location unconfirmed</h2><p class=m>The job page didn't show where the role is, "
                     "so it may not be in Singapore.</p>" + table(unconf))
    if base:
        names = sorted({r.name for r, _, _ in base})
        parts.append(f"<h2>First scan: already open</h2><p>{len(base)} matching roles across {len(names)} companies "
                     "were already open when each company was first checked. The full list is in the attached "
                     "CSV; from the next run only new ones appear.</p>")
    parts.append("<h2>Check these by hand</h2>")
    if probs:
        parts.append("<div class=warn>These were <b>not</b> fully confirmed today. \"No new jobs\" does not apply to them.</div><table>")
        for r in probs:
            parts.append(f"<tr><td class=c>{e(r.name)}</td><td>{e(_why(r))}<br><a href='{e(r.url)}'>Open careers page</a></td></tr>")
        parts.append("</table>")
    else:
        parts.append("<p>Every company was read successfully.</p>")
    parts.append("<h2>Read OK, nothing new</h2><p class=m>" +
                 e(", ".join(f"{r.name} ({r.raw} read, {r.matched} match)" for r in oks if not r.new and not r.baseline)) +
                 "</p></body></html>")
    return "".join(parts)


def render_text(results, today) -> str:
    new, unconf, base, probs, oks = _split(results)
    lines = [f"Job watcher {today}", _headline(new, unconf, probs, oks), ""]
    for r, j, t in sorted(new, key=lambda x: (ORDER[x[2]], x[0].name)):
        lines.append(f"- [{t}] {r.name}: {j.title}\n  {j.url}")
    if unconf:
        lines += ["", "LOCATION UNCONFIRMED:"] + [f"- {r.name}: {j.title}\n  {j.url}" for r, j, _ in unconf]
    lines += ["", "CHECK BY HAND (not fully confirmed today):"]
    lines += [f"- {r.name}: {_why(r)}\n  {r.url}" for r in probs]
    return "\n".join(lines)


def baseline_csv(results) -> str:
    import io
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["company", "title", "experience_tier", "why", "location_check", "url"])
    for r in results:
        for j, t in r.baseline:
            w.writerow([r.name, j.title, t, j.exp_note, j.loc_status, j.url])
    return buf.getvalue()


def send_email(subject, html_body, text_body, attachments):
    user, pw = os.environ["SMTP_USER"], os.environ["SMTP_PASS"]
    msg = EmailMessage()
    msg["Subject"], msg["From"], msg["To"] = subject, user, os.environ.get("EMAIL_TO", user)
    msg.set_content(text_body)
    msg.add_alternative(html_body, subtype="html")
    for fname, data in attachments:
        msg.add_attachment(data.encode("utf-8"), maintype="text", subtype="csv", filename=fname)
    host, port = os.environ.get("SMTP_HOST", "smtp.gmail.com"), int(os.environ.get("SMTP_PORT", "465"))
    with smtplib.SMTP_SSL(host, port, context=ssl.create_default_context()) as s:
        s.login(user, pw)
        s.send_message(msg)



def _md(t: str) -> str:
    """Make arbitrary text safe inside a markdown link label."""
    return t.replace("[", "\\[").replace("]", "\\]").replace("@", "@\u200b")


def render_markdown(results, today):
    """-> (main issue body, [extra comment chunks for the first-scan list])"""
    owner = os.environ.get("GITHUB_REPOSITORY_OWNER", "")
    new, unconf, base, probs, oks = _split(results)
    L = []
    if owner:
        L.append(f"@{owner}\n")
    L.append(f"**{_headline(new, unconf, probs, oks)}**\n")

    def bullets(rows):
        for r, j, _ in sorted(rows, key=lambda x: (x[0].name.lower(), x[1].title.lower())):
            extra = " · ".join(x for x in (j.location or j.country, j.exp_note) if x)
            loc = f" · _{_md(extra)}_" if extra else ""
            L.append(f"- **{_md(r.name)}**: [{_md(j.title)}]({j.url}){loc}")

    L.append("## New roles")
    if new:
        for tag in TIERS:
            rows = [x for x in new if x[2] == tag]
            if rows:
                L.append(f"\n### {TAG_LABEL[tag]} ({len(rows)})")
                bullets(rows)
    else:
        L.append("Nothing new at the companies that were read successfully.")
    if unconf:
        L.append(f"\n## New, but location unconfirmed ({len(unconf)})\n"
                 "The job page didn't show where the role is, so it may not be in Singapore.\n")
        bullets(unconf)
    if base:
        names = sorted({r.name for r, _, _ in base})
        top_n = sum(1 for _, _, t in base if t in ("fit", "likely", "mixed"))
        L.append(f"\n## First scan: already open\n{len(base)} matching roles across {len(names)} companies were "
                 f"already open when each company was first checked. The {top_n} most promising (asks 0–2 years, "
                 "early-career wording, or mixed) are listed in the comments below. Everything, including the rest, is "
                 "in `first_scan.csv` in the run's downloadable files. From the next run only new roles appear.")
    L.append("\n## Check these by hand")
    if probs:
        L.append("> These were **not** confirmed today, so \"no new jobs\" does not apply to them.\n")
        for r in probs:
            L.append(f"- **{_md(r.name)}**: {_md(_why(r))} · [open careers page]({r.url})")
    else:
        L.append("Every company was read successfully.")
    L.append("\n## Read OK, nothing new\n" +
             ", ".join(f"{_md(r.name)} ({r.raw} read, {r.matched} match)" for r in oks if not r.new and not r.baseline))
    body = "\n".join(L)
    if len(body) > 60000:
        body = body[:60000] + "\n\n…(cut: too long for one post)"

    base = [x for x in base if x[2] in ("fit", "likely", "mixed")]   # keep the first-scan comments short
    chunks, cur = [], ""
    for name in sorted({r.name for r, _, _ in base}):
        header = f"### {_md(name)}\n"
        lines = [f"- [{_md(j.title)}]({j.url}) ({t})" + (f" · _{_md(j.exp_note)}_" if j.exp_note else "")
                 + (" · ❓ location unconfirmed" if j.loc_status == "unconfirmed" else "") + "\n"
                 for r, j, t in sorted(base, key=lambda x: (ORDER[x[2]], x[1].title.lower())) if r.name == name]
        if len(cur) + len(header) + len(lines[0]) > 50000:
            chunks.append(cur)
            cur = ""
        cur += header
        for ln in lines:
            if len(cur) + len(ln) > 50000:          # split long lists line by line
                chunks.append(cur)
                cur = header.rstrip() + " (continued)\n"
            cur += ln
        cur += "\n"
    if cur:
        chunks.append(cur)
    if len(chunks) > 8:
        chunks = chunks[:8] + ["…the rest of the list is in `first_scan.csv` (run's downloadable files)."]
    return body, chunks


def post_issue(title, body, comments):
    """Post the digest as an issue in this repo using the run's built-in GITHUB_TOKEN.
    GitHub then emails the @mentioned repo owner through their normal notifications."""
    repo, tok = os.environ["GITHUB_REPOSITORY"], os.environ["GITHUB_TOKEN"]
    h = {"Authorization": f"Bearer {tok}", "Accept": "application/vnd.github+json",
         "X-GitHub-Api-Version": "2022-11-28"}
    r = requests.post(f"https://api.github.com/repos/{repo}/issues", headers=h,
                      json={"title": title, "body": body}, timeout=TIMEOUT)
    r.raise_for_status()
    num = r.json()["number"]
    for c in comments:
        requests.post(f"https://api.github.com/repos/{repo}/issues/{num}/comments", headers=h,
                      json={"body": c}, timeout=TIMEOUT).raise_for_status()


# ───────────────────────── main ─────────────────────────
def load_companies(only=None):
    with open(ROOT / "companies.csv", newline="", encoding="utf-8") as fh:
        rows = list(csv.DictReader(fh))
    if only:
        want = {x.strip().lower() for x in only.split(",")}
        rows = [r for r in rows if r["name"].lower() in want]
    return rows


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", help="comma-separated company names (for testing)")
    ap.add_argument("--no-email", action="store_true")
    ap.add_argument("--no-state", action="store_true", help="don't save state (test runs)")
    args = ap.parse_args()

    t0 = time.time()
    budget = int(os.environ.get("JOB_TIME_BUDGET_MIN", "50")) * 60       # stay inside the workflow's time limit
    browse_deadline, desc_deadline = t0 + 0.55 * budget, t0 + 0.9 * budget
    rows, kw, state, today = load_companies(args.only), load_keywords(), load_state(), date.today().isoformat()
    print(f"Checking {len(rows)} companies (time budget {budget // 60} min)…")

    fetched: dict[str, Fetch] = {}
    api_rows = [r for r in rows if detect(r["url"]) in API]
    with ThreadPoolExecutor(8) as ex:
        for r, f in zip(api_rows, ex.map(api_fetch, api_rows)):
            fetched[r["name"]] = f
            print(f"  [api] {r['name']}: {f.raw} read" + (f" ERROR {f.error}" if f.error else ""), flush=True)

    need_browser = [r for r in rows if detect(r["url"]) == "browser"
                    or (r["name"] in fetched and (fetched[r["name"]].error or fetched[r["name"]].raw == 0))]
    mains = [(r["name"] + "||main", r["url"]) for r in need_browser]
    variants = [(f"{r['name']}||{label}", v) for r in need_browser if detect(r["url"]) == "browser"
                for label, v in country_variants(r["url"])]
    bres = run_browser_batch(mains + variants, procs=int(os.environ.get("JOB_BROWSER_PROCS", "3")),
                             deadline=browse_deadline)
    for r in need_browser:
        main = bres[r["name"] + "||main"]
        for label in ("jp", "uk"):                       # jobs found by the Japan / UK versions of the link
            extra = bres.get(f"{r['name']}||{label}")
            if extra and not extra.error:
                have = {j.id for j in main.jobs}
                main.jobs += [j for j in extra.jobs if j.id not in have]
        old = fetched.get(r["name"])
        if old is None or main.raw > old.raw:
            fetched[r["name"]] = main
        elif old.error and not main.error:
            fetched[r["name"]] = main

    verify_locations(fetched, state, kw, deadline=desc_deadline)

    results = []
    for r in rows:
        if detect(r["url"]) == "skip":
            results.append(Result(r["name"], r["url"], "skipped", r["note"] or "Not checked automatically"))
        else:
            results.append(evaluate(r["name"], r["url"], fetched[r["name"]], state, kw, today))

    n_new = sum(len(r.new) for r in results)
    n_prob = sum(1 for r in results if r.status != "ok" or r.warn)
    html_body, text_body = render_html(results, today), render_text(results, today)
    md_body, md_chunks = render_markdown(results, today)
    OUT_DIR.mkdir(exist_ok=True)
    (OUT_DIR / "digest.html").write_text(html_body, encoding="utf-8")
    attachments = []
    if any(r.baseline for r in results):
        (OUT_DIR / "first_scan.csv").write_text(baseline_csv(results), encoding="utf-8")
        attachments.append(("first_scan_open_roles.csv", baseline_csv(results)))
    print(f"\n{n_new} new roles, {n_prob} companies need a manual look. Digest: output/digest.html")

    if not args.no_email:
        subject = f"Job watcher {today}: {n_new} new, {n_prob} to check"
        if os.environ.get("GITHUB_TOKEN") and os.environ.get("GITHUB_REPOSITORY"):
            post_issue(subject, md_body, md_chunks)
            print("Digest posted as a GitHub issue (GitHub emails you the notification).")
        elif os.environ.get("SMTP_USER") and os.environ.get("SMTP_PASS"):
            send_email(subject, html_body, text_body, attachments)
            print("Email sent.")
        else:
            raise SystemExit("No way to deliver the digest (no GITHUB_TOKEN or SMTP_*), so state NOT saved.")
    if not args.no_state:
        save_state(state)  # only after the digest was delivered, so nothing is lost if sending fails


if __name__ == "__main__":
    main()
