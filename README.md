# Job watcher

Every morning (08:00 Singapore) this opens each careers page in a real headless browser, finds **new**
sales / sales-engineer / product roles in Singapore, and posts a digest that GitHub emails to you. Early-career roles are
listed first; senior-looking ones are listed last but never hidden.

**It never fails silently.** Any company that could not be read (blocked, 0 listings, partial list) is
listed under "Check these by hand" with a direct link, so "nothing new" only ever means "nothing new at
the companies that were confirmed read".

## Setup (about 5 minutes, no passwords or secrets)

1. Create a **private** GitHub repo and upload everything in this folder (the `.github` folder included).
2. In the repo, open the **Actions** tab, pick "daily-job-check", and press **Run workflow**. The first run takes 20 to 40 minutes.
3. When it finishes, it posts the digest as a new **Issue** in your repo that @mentions you, and GitHub emails you
   the notification. If no email arrives, check the **Issues** tab and the bell icon, and make sure
   GitHub > Settings > Notifications has email switched on.

The first digest lists every matching role already open (in comments under the issue, and as
`first_scan.csv` in the run's downloadable files). After that, each day only shows what is new.

## Fixing a site that fails

Open the finished run in the Actions tab, download the **output-and-debug** artifact, and send me the
`debug/<company>.png` and `.html` for the failing sites. That is enough for me to adjust the reader.
Expect to do this for a handful of sites in week one.

## Editing

- `companies.csv`: add, remove, or fix links. Use a link that is already filtered to Singapore where possible.
- `keywords.json`: role words to match, early-career words, senior words, and words to exclude.
- Test locally: `pip install -r requirements.txt && python -m playwright install chromium`, then
  `python checker.py --only "Google,Red Hat" --no-email --no-state` and open `output/digest.html`.

## Limits

- LinkedIn is not scraped (blocks bots, breaks their terms). Use LinkedIn's own saved-search email alerts.
- On company-built sites without a Singapore filter in the link, cards that show no location are kept
  (to avoid dropping junior roles), so you may see an occasional non-Singapore role there.
- If GitHub ever pauses the schedule (it can after long repo inactivity), press "Enable workflow" in Actions.

Optional: to get a normal email instead, set repo secrets SMTP_USER, SMTP_PASS (Gmail app password) and EMAIL_TO, and remove the GITHUB_TOKEN line from daily.yml.
