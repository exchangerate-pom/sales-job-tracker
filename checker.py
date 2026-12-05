#!/usr/bin/env python3
"""Daily job watcher: reads each company's careers page, finds NEW roles in
sales / sales engineering / product, and emails a digest. Never hides failures.

    python checker.py                      # full run (emails if SMTP_* set)
    python checker.py --only "Google,Red Hat" --no-email --no-state   # test
"""
from __future__ import annotations

import argparse
import csv
import html
import json
import os
import re
import smtplib
import ssl
from concurrent.futures import ThreadPoolExecutor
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

SG = re.compile(r"singapore|\bsgp\b|\bsg\b", re.I)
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


@dataclass
class Fetch:
    raw: int = 0                                   # listings read, before any filtering
    jobs: list = field(default_factory=list)       # Singapore-eligible listings
    error: str = ""
    via: str = ""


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


# ───────────────────────── keyword filter ─────────────────────────
def _rx(words):
    return re.compile(r"(?<![a-z0-9])(?:" + "|".join(re.escape(w) for w in words) + r")(?![a-z0-9])", re.I)


def load_keywords():
    kw = json.loads((ROOT / "keywords.json").read_text(encoding="utf-8"))
    return {k: _rx(kw[f"{k}_keywords"]) for k in ("role", "early", "senior", "exclude")}


def classify(job: Job, kw) -> str | None:
    """None = not a target role. Otherwise 'early' | 'normal' | 'senior' (display order only)."""
    t = job.title
    if not kw["role"].search(t) or kw["exclude"].search(t):
        return None
    if job.early or kw["early"].search(t):
        return "early"
    if kw["senior"].search(t):
        return "senior"
    return "normal"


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


def fetch_workday(url: str) -> Fetch:
    u = urlparse(url)
    tenant = u.netloc.split(".")[0]
    parts = [s for s in u.path.split("/") if s]
    if parts and re.fullmatch(r"[a-z]{2}-[A-Z]{2}", parts[0]):
        parts = parts[1:]
    site = parts[0]
    facets = {k: v for k, v in parse_qs(u.query).items() if k in WD_FACETS}
    has_loc = any(k in facets for k in ("locationCountry", "locations", "Location_Country"))
    base = f"https://{u.netloc}"
    api = f"{base}/wday/cxs/{tenant}/{site}/jobs"
    jobs, raw, offset, total = [], 0, 0, None
    while offset < 600:
        r = requests.post(
            api, timeout=TIMEOUT, headers={"User-Agent": UA, "Accept": "application/json"},
            json={"appliedFacets": facets, "limit": 20, "offset": offset,
                  "searchText": "" if has_loc else "Singapore"})
        r.raise_for_status()
        d = r.json()
        total = d.get("total", 0) if total is None else total
        posts = d.get("jobPostings", [])
        if not posts:
            break
        for p in posts:
            raw += 1
            loc = p.get("locationsText", "")
            if not has_loc and not (SG.search(loc) or re.match(r"\d+ locations?", loc, re.I)):
                continue
            jobs.append(Job(p["externalPath"], p["title"], f"{base}/{site}{p['externalPath']}",
                            loc, p.get("postedOn", "")))
        offset += 20
        if offset >= total:
            break
    return Fetch(raw, jobs, via="workday-api")


def fetch_greenhouse(url: str) -> Fetch:
    board = [s for s in urlparse(url).path.split("/") if s][0]
    data = _get(f"https://boards-api.greenhouse.io/v1/boards/{board}/jobs").get("jobs", [])
    jobs = []
    for j in data:
        loc = (j.get("location") or {}).get("name", "")
        if SG.search(loc):
            jobs.append(Job(str(j["id"]), j["title"], j["absolute_url"], loc))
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
            jobs.append(Job(j["id"], j["text"], j["hostedUrl"], loc))
    return Fetch(len(data), jobs, via="lever-api")


def fetch_ashby(url: str) -> Fetch:
    org = [s for s in urlparse(url).path.split("/") if s][0]
    data = _get(f"https://api.ashbyhq.com/posting-api/job-board/{org}").get("jobs", [])
    jobs = []
    for j in data:
        locs = [j.get("location", "")] + [x.get("location", "") for x in j.get("secondaryLocations", []) or []]
        if any(SG.search(l or "") for l in locs):
            jobs.append(Job(j["id"], j["title"], j["jobUrl"], "; ".join(l for l in locs if l)))
    return Fetch(len(data), jobs, via="ashby-api")


def fetch_amazon(url: str) -> Fetch:
    jobs, raw = [], 0
    for off in range(0, 500, 100):
        batch = _get("https://www.amazon.jobs/en/search.json",
                     params={"normalized_country_code[]": "SGP", "sort": "recent",
                             "result_limit": 100, "offset": off}).get("jobs", [])
        if not batch:
            break
        for j in batch:
            raw += 1
            loc = f"{j.get('normalized_location', '')} {j.get('location', '')}"
            if SG.search(loc):
                jobs.append(Job(str(j.get("id_icims") or j["id"]), j["title"],
                                "https://www.amazon.jobs" + j["job_path"],
                                j.get("normalized_location", ""), j.get("posted_date", "")))
        if len(batch) < 100:
            break
    return Fetch(raw, jobs, via="amazon-api")


def fetch_oracle(url: str) -> Fetch:
    u = urlparse(url)
    site = re.search(r"/sites/([^/]+)", u.path).group(1)
    loc_id = (parse_qs(u.query).get("locationId") or [""])[0]
    jobs, raw, offset = [], 0, 0
    while offset < 300:
        finder = f"findReqs;siteNumber={site},limit=25,offset={offset},sortBy=POSTING_DATES_DESC"
        if loc_id:
            finder += f",locationId={loc_id}"
        d = _get(f"https://{u.netloc}/hcmRestApi/resources/latest/recruitingCEJobRequisitions",
                 params={"onlyData": "true", "expand": "requisitionList.secondaryLocations", "finder": finder})
        items = d.get("items", [])
        reqs = items[0].get("requisitionList", []) if items else []
        if not reqs:
            break
        for x in reqs:
            raw += 1
            loc = x.get("PrimaryLocation", "")
            if not loc_id and not SG.search(loc):
                continue
            jobs.append(Job(str(x["Id"]), x["Title"],
                            f"https://{u.netloc}/hcmUI/CandidateExperience/en/sites/{site}/job/{x['Id']}",
                            loc, x.get("PostedDate", "")))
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
        # Link already filtered to Singapore, or the card says Singapore, or the card
        # shows no location at all (kept, so a junior role is never dropped for that).
        if sg or SG.search(text) or len(text) < 90:
            jobs.append(Job(j["url"], j["title"], j["url"], "" if sg else text[:100], early=early))
    return Fetch(len(found), jobs, via="browser")


def run_browser_batch(items) -> dict:
    out = {}
    try:
        from playwright.sync_api import sync_playwright
    except ImportError:
        return {n: Fetch(error="Playwright not installed", via="browser") for n, _ in items}
    with sync_playwright() as p:
        browser = p.chromium.launch(args=["--disable-blink-features=AutomationControlled"])
        for name, url in items:
            ctx = browser.new_context(user_agent=UA, locale="en-SG", timezone_id="Asia/Singapore",
                                      viewport={"width": 1366, "height": 900})
            page = ctx.new_page()
            try:
                out[name] = browse(page, clean_url(url))
                if out[name].raw == 0:
                    _dump_debug(page, name)
            except Exception as e:
                out[name] = Fetch(error=f"{type(e).__name__}: {str(e)[:140]}", via="browser")
                _dump_debug(page, name)
            finally:
                ctx.close()
            print(f"  [browser] {name}: {out[name].raw} read" + (f" ERROR {out[name].error}" if out[name].error else ""))
        browser.close()
    return out


# ───────────────────────── state + evaluation ─────────────────────────
def load_state():
    if STATE_FILE.exists():
        s = json.loads(STATE_FILE.read_text(encoding="utf-8"))
        s.setdefault("seen", {})
        s.setdefault("health", {})
        return s
    return {"seen": {}, "health": {}}


def save_state(state):
    STATE_FILE.parent.mkdir(exist_ok=True)
    STATE_FILE.write_text(json.dumps(state, indent=1, sort_keys=True), encoding="utf-8")


ORDER = {"early": 0, "normal": 1, "senior": 2}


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
    matches = [(j, t) for j in f.jobs if (t := classify(j, kw))]
    matches.sort(key=lambda m: (ORDER[m[1]], m[0].title.lower()))
    res.matched = len(matches)
    first_scan = name not in state["seen"]
    seen = state["seen"].setdefault(name, {})
    if first_scan:
        res.baseline = matches
    else:
        res.new = [m for m in matches if m[0].id not in seen]
    for j, _ in matches:
        seen.setdefault(j.id, {"t": j.title, "d": today})
    return res


# ───────────────────────── digest ─────────────────────────
TAG_LABEL = {"early": "⭐ Early-career signals", "normal": "Other new roles",
             "senior": "Look senior (shown in case)"}


def render_html(results, today, banner="") -> str:
    e = html.escape
    new = [(r, j, t) for r in results for j, t in r.new]
    base = [(r, j, t) for r in results for j, t in r.baseline]
    probs = [r for r in results if r.status in ("problem", "skipped")]
    oks = [r for r in results if r.status == "ok"]

    def table(rows):
        out = ["<table>"]
        for r, j, t in sorted(rows, key=lambda x: (ORDER[x[2]], x[0].name.lower(), x[1].title.lower())):
            loc = f"<br><span class=m>{e(j.location)}</span>" if j.location else ""
            out.append(f"<tr><td class=c>{e(r.name)}</td><td><a href='{e(j.url)}'>{e(j.title)}</a>{loc}</td></tr>")
        return "".join(out) + "</table>"

    parts = [f"""<html><head><meta charset=utf-8><style>
body{{font:14px/1.45 -apple-system,Segoe UI,Arial,sans-serif;color:#1d1d1f;max-width:760px;margin:0 auto;padding:16px}}
h1{{font-size:20px}}h2{{font-size:16px;margin:26px 0 6px;border-bottom:1px solid #ddd;padding-bottom:4px}}
table{{border-collapse:collapse;width:100%}}td{{padding:6px 8px;border-bottom:1px solid #eee;vertical-align:top}}
td.c{{width:140px;font-weight:600}}.m{{color:#777;font-size:12px}}a{{color:#0b57d0}}
.warn{{background:#fff4e5;border-left:4px solid #e8890c;padding:8px 12px;margin:8px 0}}
.ban{{background:#eef3ff;border-left:4px solid #0b57d0;padding:8px 12px}}</style></head><body>"""]
    if banner:
        parts.append(f"<div class=ban>{banner}</div>")
    parts.append(f"<h1>Job watcher: {e(today)}</h1><p><b>{len(new)}</b> new roles &nbsp;·&nbsp; "
                 f"<b>{len(oks)}</b> companies read OK &nbsp;·&nbsp; <b>{len(probs)}</b> need a manual look</p>")

    parts.append("<h2>New roles</h2>")
    if new:
        for tag in ("early", "normal", "senior"):
            rows = [x for x in new if x[2] == tag]
            if rows:
                parts.append(f"<p><b>{TAG_LABEL[tag]}</b> ({len(rows)})</p>{table(rows)}")
    else:
        parts.append("<p>Nothing new at the companies that were read successfully.</p>")

    if base:
        names = sorted({r.name for r, _, _ in base})
        parts.append(f"<h2>First scan: already open</h2><p>{len(base)} matching roles across {len(names)} companies "
                     "were already open when each company was first checked. The full list is in the attached "
                     "CSV; from the next run only new ones appear.</p><p class=m>"
                     + e(", ".join(f"{n} ({sum(1 for r, _, _ in base if r.name == n)})" for n in names)) + "</p>")

    parts.append("<h2>Check these by hand</h2>")
    if probs:
        parts.append("<div class=warn>These were <b>not</b> confirmed today. \"No new jobs\" does not apply to them.</div><table>")
        for r in probs:
            parts.append(f"<tr><td class=c>{e(r.name)}</td><td>{e(r.reason)}<br>"
                         f"<a href='{e(r.url)}'>Open careers page</a></td></tr>")
        parts.append("</table>")
    else:
        parts.append("<p>Every company was read successfully.</p>")

    parts.append("<h2>Read OK, nothing new</h2><p class=m>" +
                 e(", ".join(f"{r.name} ({r.raw} read, {r.matched} match)" for r in oks if not r.new and not r.baseline)) +
                 "</p></body></html>")
    return "".join(parts)


def render_text(results, today) -> str:
    lines = [f"Job watcher {today}", ""]
    new = [(r, j, t) for r in results for j, t in r.new]
    lines.append(f"NEW ROLES: {len(new)}")
    for r, j, t in sorted(new, key=lambda x: (ORDER[x[2]], x[0].name)):
        lines.append(f"- [{t}] {r.name}: {j.title}\n  {j.url}")
    lines += ["", "CHECK BY HAND (not confirmed today):"]
    for r in results:
        if r.status != "ok":
            lines.append(f"- {r.name}: {r.reason}\n  {r.url}")
    return "\n".join(lines)


def baseline_csv(results) -> str:
    import io
    buf = io.StringIO()
    w = csv.writer(buf)
    w.writerow(["company", "title", "signal", "location", "url"])
    for r in results:
        for j, t in r.baseline:
            w.writerow([r.name, j.title, t, j.location, j.url])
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
    new = [(r, j, t) for r in results for j, t in r.new]
    base = [(r, j, t) for r in results for j, t in r.baseline]
    probs = [r for r in results if r.status != "ok"]
    oks = [r for r in results if r.status == "ok"]
    L = []
    if owner:
        L.append(f"@{owner}\n")
    L.append(f"**{len(new)} new roles · {len(oks)} companies read OK · {len(probs)} need a manual look**\n")
    L.append("## New roles")
    if new:
        for tag in ("early", "normal", "senior"):
            rows = sorted([x for x in new if x[2] == tag], key=lambda x: (x[0].name.lower(), x[1].title.lower()))
            if rows:
                L.append(f"\n### {TAG_LABEL[tag]} ({len(rows)})")
                for r, j, _ in rows:
                    loc = f" · {_md(j.location)}" if j.location else ""
                    L.append(f"- **{_md(r.name)}**: [{_md(j.title)}]({j.url}){loc}")
    else:
        L.append("Nothing new at the companies that were read successfully.")
    if base:
        names = sorted({r.name for r, _, _ in base})
        L.append(f"\n## First scan: already open\n{len(base)} matching roles across {len(names)} companies were "
                 "already open when each company was first checked. They are listed in the comments below; "
                 "from the next run only new ones appear.")
    L.append("\n## Check these by hand")
    if probs:
        L.append("> These were **not** confirmed today, so \"no new jobs\" does not apply to them.\n")
        for r in probs:
            L.append(f"- **{_md(r.name)}**: {_md(r.reason)} · [open careers page]({r.url})")
    else:
        L.append("Every company was read successfully.")
    L.append("\n## Read OK, nothing new\n" +
             ", ".join(f"{_md(r.name)} ({r.raw} read, {r.matched} match)" for r in oks if not r.new and not r.baseline))
    body = "\n".join(L)
    if len(body) > 60000:
        body = body[:60000] + "\n\n…(cut: too long for one post)"

    chunks, cur = [], ""
    for name in sorted({r.name for r, _, _ in base}):
        header = f"### {_md(name)}\n"
        lines = [f"- [{_md(j.title)}]({j.url}) ({t})\n" for r, j, t in base if r.name == name]
        if len(cur) + len(header) + (len(lines[0]) if lines else 0) > 50000:
            chunks.append(cur)
            cur = ""
        cur += header
        for ln in lines:
            if len(cur) + len(ln) > 50000:          # split long lists line by line
                chunks.append(cur)
                cur = header.replace("###", "###", 1).rstrip() + " (continued)\n"
            cur += ln
        cur += "\n"
    if cur:
        chunks.append(cur)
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

    rows, kw, state, today = load_companies(args.only), load_keywords(), load_state(), date.today().isoformat()
    print(f"Checking {len(rows)} companies…")

    fetched: dict[str, Fetch] = {}
    api_rows = [r for r in rows if detect(r["url"]) in API]
    with ThreadPoolExecutor(8) as ex:
        for r, f in zip(api_rows, ex.map(api_fetch, api_rows)):
            fetched[r["name"]] = f
            print(f"  [api] {r['name']}: {f.raw} read" + (f" ERROR {f.error}" if f.error else ""))

    need_browser = [r for r in rows if detect(r["url"]) == "browser"
                    or (r["name"] in fetched and (fetched[r["name"]].error or fetched[r["name"]].raw == 0))]
    if need_browser:
        bres = run_browser_batch([(r["name"], r["url"]) for r in need_browser])
        for r in need_browser:
            old, new = fetched.get(r["name"]), bres[r["name"]]
            if old is None or new.raw > old.raw:
                fetched[r["name"]] = new
            elif old.error and not new.error:
                fetched[r["name"]] = new

    results = []
    for r in rows:
        if detect(r["url"]) == "skip":
            results.append(Result(r["name"], r["url"], "skipped", r["note"] or "Not checked automatically"))
        else:
            results.append(evaluate(r["name"], r["url"], fetched[r["name"]], state, kw, today))

    n_new = sum(len(r.new) for r in results)
    n_prob = sum(1 for r in results if r.status != "ok")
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
