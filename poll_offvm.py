#!/usr/bin/env python3
"""
Off-VM backup poller (lever M1, built 2026-12-03) — a standalone port of
BRAIN's fast_detect.py fetch/diff machinery for GitHub Actions runners.

Polls the ATS boards in watchlist.json (or hot_boards.json with --hot),
diffs posting IDs against seen.json (stable key ats:company:jobId), and
appends every genuinely NEW posting record to finds.jsonl (one JSON
object per line). It NEVER queues anything itself: the VM-side
offvm_pull.py applies fast_detect's exact kill filter (dead req ids,
lane match, queue_filter prescreen) and the Groq cheap screen before
anything reaches fresh_queue.json, deduped against fast_seen.json and
the live queue — so this poller and the local fast_detect can run in
tandem as co-primaries without ever double-queueing.

- FIRST-EVER run (no seen.json) silently baselines: every current
  posting is recorded as seen and nothing is emitted.
- Per-platform baseline: a platform with zero keys in seen.json
  baselines silently on its first poll, exactly like fast_detect.
- Etiquette inherited from fast_detect: adaptive per-host timeout,
  one retry on 5xx only, hard stop on 429 for that host for the run,
  cross-run Retry-After cooldowns in host_cooldowns.json.
"""
import fcntl
import contextvars
import html as html_lib
import json, math, random, re, sys, threading, time, urllib.request, urllib.error
from concurrent.futures import ThreadPoolExecutor, wait
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).parent
WATCH_FILE = HERE / "watchlist.json"
SEEN_FILE = HERE / "seen.json"
QUEUE_FILE = HERE / "fresh_queue.json"  # unused off-VM (kept for merge-code parity)
FINDS_FILE = HERE / "finds.jsonl"
LAST_RUN_FILE = HERE / "results" / "last_run.json"
ERRORS_FILE = HERE / "detect_errors.json"  # per-board failure census (2026-11-27 self-improvement: errors were counted but their reasons discarded, so ~150 boards failed every poll invisibly)
UA = {"User-Agent": "Mozilla/5.0 (X11; Linux x86_64) job-scout-fast/1.0"}
# Per-request timeout — ADAPTIVE since 2026-12-01 (latency fix): main()
# probes live endpoint latency at run start and rescales this global
# (clamp 15-90s) plus the fetch-pool width. The old fixed 10s sat BELOW
# the measured egress latency floor (~20s/request on 2026-12-01, near-
# constant regardless of response size or concurrency up to 48), so
# virtually every board failed or deadline-starved. 30 is only the
# pre-probe default for import-time callers.
TIMEOUT = 30
# Fetch-phase deadline (2026-11-24 timeout repair): the poll merges
# whatever boards have finished by this bound instead of blocking on
# every future. Four consecutive cron runs died at the 420s wrapper
# timeout with ALL fetched results (held only in memory) discarded.
# Boards unfinished at the deadline count as errors, keep their prior
# seen state, and are re-polled next run. 240s leaves ample room for
# the serialized merge + seen/queue writes inside the 420s bound.
FETCH_DEADLINE_S = 240
# Live per-run fetch deadline, set by main() from fetch_deadline_s
# (150 hot / 280 full). Parsers that adapt depth to the deadline
# (successfactors) read this global; it MUST exist at import time —
# the undefined-name version NameError'd every successfactors poll
# (vailresorts: 108 total failures) until 2026-12-01.
FETCH_DEADLINE = FETCH_DEADLINE_S

# Seen-key snapshot for incremental short-circuiting (2026-11-24
# timeout repair): loaded once in main() before the fetch phase from
# the on-disk seen file. Paginating parsers stop once a full page is
# entirely already-seen — the feeds are newest-first, so everything
# past that page is seen too. Read-only during the fetch phase; the
# merge phase re-reads the authoritative seen state under the flock
# exactly as before.
SEEN_SNAPSHOT = set()

# Per-board page-enrichment cap for the sitemap parsers (Phenom /
# ApplicantPro fetch up to this many individual job pages per board
# per poll for exact titles/dates). ADAPTIVE since 2026-12-01: main()
# rescales it by probed latency — at ~20s/request a fixed 30-page cap
# lets a few enrichment-heavy boards hold pool workers for 10+
# minutes and deadline-starves the rest of the poll (326 of 650
# boards DeadlineTimeout in the first verification run).
ENRICH_CAP = 30

def _page_all_seen(ats, company, ids):
    if not ids or not SEEN_SNAPSHOT:
        return False
    return all(f"{ats}:{company}:{i}" in SEEN_SNAPSHOT for i in ids)

# Lane keywords — case-insensitive substring match on the posting TITLE.
LANE_KEYS = [
    "aml", "bsa", "compliance", "fraud", "sanctions", "kyc", "edd",
    "financial crimes", "risk", "derivatives", "trading operations",
    "instructional design", "trainer", "ai trainer", "data annotator",
    "coordinator", "dispatch", "logistics", "operations",
    "trainee", "apprentice", "claims",
    # criteria v2 §6 additions (Oct 26 — measured on pass-#2 boards: only
    # 151 of 2,022 postings matched the old keys). "claim" singular subsumes
    # "claims" ("Claim Specialist" carries no plural). "learning experience"
    # is phrase-only (bare "learning" = Machine Learning noise). support /
    # field are phrase-only per the same measurement (bare forms too noisy):
    # support -> "support specialist" / "customer support";
    # field -> "field technician" / "field support".
    "instructor", "customer success", "implementation", "enablement",
    "mentor", "training", "learning experience", "claim", "underwrit",
    "audit", "quality", "customer experience", "coding", "coach",
    "support specialist", "customer support",
    "field technician", "field support",
    # criteria v3 additions (2026-12-02, false-kill audit F4): the v2
    # keyword set made whole title families invisible — "Member
    # Relations Program Manager" and "Client Relations Specialist"
    # (Dec 1 DWS filings #1283/#1284) match NO v2 key, and "Program
    # Assistant" matched only via other words. relations / assistant /
    # program / client / member are the audit-named additions. Bare
    # "support" stays phrase-only (v2 measurement: too noisy).
    "relations", "assistant", "program", "client", "member",
]

def now_iso():
    return datetime.now(timezone.utc).isoformat()

def iso_or_none(v):
    """Normalize a feed date (epoch ms/s or ISO string) to an ISO string."""
    if v is None:
        return None
    try:
        if isinstance(v, (int, float)):
            if v > 1e12:
                v = v / 1000
            return datetime.fromtimestamp(v, timezone.utc).isoformat()
        s = str(v).strip()
        if not s:
            return None
        if s.endswith(" UTC"):  # Recruitee published_at format
            s = s[:-4] + "+00:00"
        dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return dt.isoformat()
    except Exception:
        return str(v)

class HttpError(Exception):
    def __init__(self, code):
        self.code = code

# ---------------- conditional-request polling (ETag) ----------------
# Machinery fix 2026-12-01, item 1 (first-applicant intel U1 —
# ~/workspace/research/first-applicant-intel-2026-12-01.md §3/§6):
# Greenhouse, Lever, Ashby, SmartRecruiters, Personio, Teamtailor,
# Breezy and Pinpoint honour ETag/Last-Modified validators (304
# measured live by practitioner probes). Sending If-None-Match turns
# an unchanged board's full payload into a header-only 304, which is
# the hot tier's biggest cycle-time win. Recruitee / Workable /
# Rippling / BambooHR are measured no-validator (or no-store) and are
# deliberately NOT in the family set below.
#
# SAFETY INVARIANT (the report's core rule): a validator is persisted
# to etag_store.json ONLY by flush_validators(), which main() calls
# AFTER the merge phase has written fast_seen.json. A run that dies
# mid-fetch or loses the merge lock discards its pending validators,
# so a 304 can never hide postings whose seen-state was not stored.
# A 304 on a single-request board means "unchanged". On the one
# paginating validator family (SmartRecruiters, newest-first), a 304
# on a later page can only follow a 200 on page 0 when page 0's change
# was an edit to an already-seen posting — new postings always land
# on page 0 and shift every later page's bytes, so no new posting can
# be hidden this way.
ETAG_FILE = HERE / "etag_store.json"
_ETAG_HOSTS_EXACT = {
    "boards-api.greenhouse.io": "greenhouse",
    "api.lever.co": "lever",
    "api.eu.lever.co": "lever",
    "api.ashbyhq.com": "ashby",
    "api.smartrecruiters.com": "smartrecruiters",
}
_ETAG_HOST_SUFFIXES = (
    (".jobs.personio.de", "personio"),
    (".jobs.personio.com", "personio"),
    (".teamtailor.com", "teamtailor"),
    (".breezy.hr", "breezy"),
    (".pinpointhq.com", "pinpoint"),
)
ENABLE_VALIDATORS = False  # main() turns this on for poll runs only
_VALIDATORS = None  # url -> {"etag":..., "lastmod":...}, lazy-loaded
_VALIDATORS_LOCK = threading.Lock()
_PENDING_VALIDATORS = {}  # captured this run; flushed after seen write
# Audit fix 2026-12-02 (D7): which board's parser captured each pending
# validator. flush_validators() persists ONLY validators whose board
# actually merged (or 304'd) this run — a board killed by the fetch
# deadline mid-pagination (SmartRecruiters is the paginating family)
# must not flush a page-0 ETag whose later pages were never merged,
# or next poll's page-0 304 blinds the board permanently.
_PENDING_VALIDATOR_SLUGS = {}  # url -> slug that captured it
_CURRENT_SLUG = contextvars.ContextVar("fd_current_slug", default=None)


class NotModified(Exception):
    """The feed answered 304 to a conditional request: unchanged
    since the run that stored the validator."""


def _validator_family(url):
    if not ENABLE_VALIDATORS:
        return None
    from urllib.parse import urlparse
    host = urlparse(url).netloc.lower()
    if host in _ETAG_HOSTS_EXACT:
        return _ETAG_HOSTS_EXACT[host]
    for suffix, fam in _ETAG_HOST_SUFFIXES:
        if host.endswith(suffix):
            return fam
    return None


def _validator_headers(url):
    """Stored If-None-Match / If-Modified-Since for this URL, or {}
    when validators don't apply. Never paired with Cache-Control:
    no-cache (breaks Lever/SmartRecruiters validators)."""
    global _VALIDATORS
    if _validator_family(url) is None:
        return {}
    with _VALIDATORS_LOCK:
        if _VALIDATORS is None:
            _VALIDATORS = {}
            try:
                if ETAG_FILE.exists():
                    _d = json.loads(ETAG_FILE.read_text())
                    if isinstance(_d, dict):
                        _VALIDATORS = _d
            except Exception:
                _VALIDATORS = {}
        # This run's pending captures are fresher than the persisted
        # store (a URL re-fetched within one run must offer the
        # validator it just received, not last run's).
        entry = _PENDING_VALIDATORS.get(url) or _VALIDATORS.get(url) or {}
    out = {}
    if entry.get("etag"):
        out["If-None-Match"] = entry["etag"]
    if entry.get("lastmod"):
        out["If-Modified-Since"] = entry["lastmod"]
    return out


def _capture_validators(url, headers):
    if _validator_family(url) is None or headers is None:
        return
    entry = {}
    etag = headers.get("ETag")
    lastmod = headers.get("Last-Modified")
    if etag:
        entry["etag"] = etag
    if lastmod:
        entry["lastmod"] = lastmod
    if entry:
        with _VALIDATORS_LOCK:
            _PENDING_VALIDATORS[url] = entry
            _PENDING_VALIDATOR_SLUGS[url] = _CURRENT_SLUG.get()


def flush_validators(allowed_slugs=None):
    """Persist this run's captured validators. Called by main() ONLY
    after fast_seen.json has been written (see invariant above).

    Audit fix 2026-12-02 (D7): when allowed_slugs is given (the boards
    that merged or 304'd this run), validators captured by any OTHER
    board — above all a board whose future died at the fetch deadline
    after capturing an early-page ETag — are DISCARDED, never flushed.
    Without this, a deadline-killed paginating board poisons its own
    validator and 304-blinds itself on every later poll."""
    if not ENABLE_VALIDATORS or not _PENDING_VALIDATORS:
        return
    with _VALIDATORS_LOCK:
        store = {}
        try:
            if ETAG_FILE.exists():
                _d = json.loads(ETAG_FILE.read_text())
                if isinstance(_d, dict):
                    store = _d
        except Exception:
            store = {}
        if allowed_slugs is None:
            store.update(_PENDING_VALIDATORS)
        else:
            for url, entry in _PENDING_VALIDATORS.items():
                if _PENDING_VALIDATOR_SLUGS.get(url) in allowed_slugs:
                    store[url] = entry
        tmp = ETAG_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(store))
        tmp.replace(ETAG_FILE)


def fetch_json(url):
    hdrs = dict(UA)
    hdrs.update(_validator_headers(url))
    req = urllib.request.Request(url, headers=hdrs)
    try:
        with urllib.request.urlopen(req, timeout=TIMEOUT) as r:
            _capture_validators(url, r.headers)
            return json.loads(r.read().decode("utf-8", "replace"))
    except urllib.error.HTTPError as e:
        if e.code == 304:
            raise NotModified(url)
        raise

def fetch_text(url, timeout=None):
    if timeout is None:
        timeout = max(TIMEOUT + 10, 25)  # tracks the adaptive TIMEOUT
    hdrs = dict(UA)
    hdrs.update(_validator_headers(url))
    req = urllib.request.Request(url, headers=hdrs)
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            _capture_validators(url, r.headers)
            return r.read().decode("utf-8", "replace")
    except urllib.error.HTTPError as e:
        if e.code == 304:
            raise NotModified(url)
        raise

# Transient transport errors (2026-11-29 self-improvement run 2):
# IncompleteRead / URLError / timeouts / connection resets are NOT
# board evidence — Nov 29 polls hit 31-42% error rates dominated by
# IncompleteRead, and the old policy retried only 5xx, so one truncated
# read failed the board for the whole run. Greenhouse Harvest guidance
# and the Nov 18-19 ScrapeTools ATS crawl (known boards answer
# 99.8-99.9% when paced) both point the same way: bounded retry with
# jittered backoff on transient transport failures. 4xx stays
# no-retry; 429 still hard-blocks the host for the run.
import http.client as _http_client

TRANSIENT_EXC = (
    _http_client.IncompleteRead,
    _http_client.RemoteDisconnected,
    urllib.error.URLError,
    TimeoutError,
    ConnectionError,
)

def _is_timeout_exc(e):
    """True when a transient exception is a request timeout, directly
    or as a URLError's wrapped reason (socket.timeout is TimeoutError
    on Python 3.10+)."""
    if isinstance(e, TimeoutError):
        return True
    return isinstance(getattr(e, "reason", None), TimeoutError)


def _with_policy_call(call_fn, url, blocked_hosts):
    """Shared policy core (2026-11-30 self-improvement run 1):
    one retry on 5xx, one retry on transient transport errors
    (jittered backoff); 429 blocks the host. call_fn takes no args.
    Safe only for idempotent calls — GETs and read-only search
    POSTs (Workday CXS jobs list, Phenom widgets, RedRover GraphQL
    query): all repeat with the same result and change no state.
    Workday guidance + practitioner retry research agree: Workday
    does not document Retry-After, so own jittered backoff governs;
    never retry 4xx other than the 429 host-block handling."""
    from urllib.parse import urlparse
    host = urlparse(url).netloc
    if blocked_hosts is not None and _is_blocked(blocked_hosts, host):
        raise HttpError(429)
    retried_5xx = False
    retried_transient = False
    while True:
        try:
            return call_fn()
        except urllib.error.HTTPError as e:
            if e.code == 429:
                if blocked_hosts is not None:
                    _mark_blocked(blocked_hosts, host)
                _record_cooldown(host, e.headers)  # item 4, 2026-12-01
                raise HttpError(429)
            if 500 <= e.code < 600 and not retried_5xx:
                retried_5xx = True
                time.sleep(0.5 + random.random() * 0.5)
                continue
            raise HttpError(e.code)
        except TRANSIENT_EXC as e:
            if _is_timeout_exc(e):
                # 2026-12-02 starvation repair: a timeout has already
                # burned the full per-request TIMEOUT of pool time.
                # Retrying it doubles the cost of exactly the boards
                # least likely to answer and was a direct contributor
                # to mass DeadlineTimeout (804 of 1,127 boards in the
                # 2026-12-02 18:33 poll, where TIMEOUT had scaled to
                # 83s, so one hung board ate ~166s of a worker against
                # a 280s fetch deadline). Fail the board for this run;
                # it re-polls next run like a deadline miss.
                raise
            if retried_transient:
                raise
            retried_transient = True
            time.sleep(0.8 + random.random() * 0.8)
            continue

def _with_policy(fetch_fn, url, blocked_hosts):
    """Shared policy: one retry on 5xx, one retry on transient
    transport errors (jittered backoff); 429 blocks the host."""
    return _with_policy_call(lambda: fetch_fn(url), url, blocked_hosts)

def fetch_with_policy(url, blocked_hosts):
    """One retry on 5xx and on transient transport errors; 429 marks
    the host blocked for the rest of the run."""
    return _with_policy(fetch_json, url, blocked_hosts)

def fetch_text_with_policy(url, blocked_hosts):
    """fetch_text with the same policy as fetch_with_policy."""
    return _with_policy(fetch_text, url, blocked_hosts)

# ---------------- per-ATS parsers -> unified records ----------------
def rec(ats, company, job_id, title, url, posted, comp):
    return {
        "key": f"{ats}:{company}:{job_id}",
        "company": company,
        "title": title or "",
        "url": url or "",
        "req_id": str(job_id),
        "ats": ats,
        "posted_at": iso_or_none(posted),
        "compensation": comp,
    }

def _gh_pay(j):
    """Greenhouse structured pay (2026-11-29, twice-daily improvement):
    pay_input_ranges is returned ONLY when pay_transparency=true is
    requested — without the flag every Greenhouse record carried
    compensation=None, so lanes could not tell published pay from
    no-pay at detect time and recovery sweeps re-fetched whole boards
    (1,500-1,800 postings/run, Nov 28-29) just to read pay. Amounts are
    in CENTS. There is no interval field: the period lives in the range
    title ("Annual Salary Range", "Hourly Pay Range"); fallback per
    practitioner field guides: max >= $20,000 reads as year. A job can
    carry several ranges (zones/countries) — span them all (min of
    mins, max of maxes) and keep the count as tiers, mirroring the
    Ashby structured span from 2026-11-28."""
    ranges = [r for r in (j.get("pay_input_ranges") or [])
              if isinstance(r, dict) and (r.get("min_cents") or r.get("max_cents"))]
    if not ranges:
        return None
    mins = [r["min_cents"] / 100 for r in ranges if r.get("min_cents")]
    maxs = [r["max_cents"] / 100 for r in ranges if r.get("max_cents")]
    title = " ".join(str(r.get("title") or "") for r in ranges).lower()
    if "hour" in title:
        interval = "hour"
    elif "week" in title:
        interval = "week"
    elif "month" in title:
        interval = "month"
    elif "year" in title or "annual" in title or "salary" in title:
        interval = "year"
    elif maxs and max(maxs) >= 20000:
        interval = "year"
    else:
        interval = ""
    return {"min": min(mins) if mins else None,
            "max": max(maxs) if maxs else None,
            "currency": ranges[0].get("currency_type") or "USD",
            "interval": interval, "tiers": len(ranges)}


def p_greenhouse(slug):
    d = fetch_with_policy(
        f"https://boards-api.greenhouse.io/v1/boards/{slug}/jobs"
        "?pay_transparency=true", BLOCKED)
    out = []
    for j in d.get("jobs", []):
        out.append(rec("greenhouse", slug, j.get("id"), j.get("title"),
                       j.get("absolute_url"),
                       j.get("first_published") or j.get("updated_at"),
                       _gh_pay(j)))
    return out

def p_lever(slug):
    d = fetch_with_policy(f"https://api.lever.co/v0/postings/{slug}?mode=json",
                          BLOCKED)
    out = []
    for j in d if isinstance(d, list) else []:
        comp = None
        sr = j.get("salaryRange") or {}
        if sr.get("min"):
            comp = {"min": sr.get("min"), "max": sr.get("max"),
                    "currency": sr.get("currency", "USD"),
                    "interval": sr.get("interval", "")}
        out.append(rec("lever", slug, j.get("id"), j.get("text"),
                       j.get("hostedUrl"), j.get("createdAt"), comp))
    return out

def p_ashby(slug):
    d = fetch_with_policy(
        f"https://api.ashbyhq.com/posting-api/job-board/{slug}?includeCompensation=true",
        BLOCKED)
    jobs = list(d.get("jobs", []))
    # Second pass for unlisted postings (isListed=false) — OPT-IN ONLY
    # since 2026-11-28 (twice-daily self-improvement): live tests Nov 20,
    # 2026 (absorblms, andela, apollo, appfolio) showed the public API
    # answers this pass with the same listed set, so it was inert while
    # costing one extra full-board request for every one of the 168
    # Ashby boards on every poll — 168 wasted requests per cycle while
    # full polls were dying on DeadlineTimeout (153 in the Nov 27
    # 23:43 poll, errors 167-553 of 642 boards, queue empty). Default
    # is now single-pass; run with --include-unlisted to restore the
    # second pass for a periodic unlisted-posting sweep. Jobs carrying
    # isListed=false in the main response are still flagged "unlisted"
    # below so the fit screen treats them carefully.
    if "--include-unlisted" in sys.argv:
        try:
            d2 = fetch_with_policy(
                f"https://api.ashbyhq.com/posting-api/job-board/{slug}"
                "?includeCompensation=true&isListed=false", BLOCKED)
            have = {j.get("id") for j in jobs}
            for j in d2.get("jobs", []):
                if j.get("id") not in have:
                    jobs.append(j)
        except Exception:
            pass
    out = []
    for j in jobs:
        comp_obj = j.get("compensation") or {}
        comp = comp_obj.get("compensationTierSummary") or \
            comp_obj.get("scrapeableCompensationSalarySummary") or None
        r = rec("ashby", slug, j.get("id"), j.get("title"),
                j.get("jobUrl") or j.get("applyUrl"),
                j.get("publishedAt"), comp)
        # Structured pay + workplace (2026-11-28, twice-daily improvement
        # run 2): the tier-summary string alone misstates multi-tier
        # postings — the live Ramp board carries tiers "OTE $425K (SF/NY)"
        # and "OTE $383K (Nationwide)" under one summary "$383K - $425K",
        # so a location-band applicant's floor is read from the wrong
        # tier. Parse every Salary component across summaryComponents AND
        # compensationTiers into one Lever-shaped span (min of mins, max
        # of maxes, tier count kept so packaging can see it is banded).
        # workplaceType is carried because Ashby isRemote is true for
        # Hybrid roles (verified live on Ramp) — geography screens must
        # use workplaceType, never isRemote.
        structured = _ashby_structured(comp_obj)
        if structured:
            r["comp_structured"] = structured
        if j.get("workplaceType"):
            r["workplace_type"] = j.get("workplaceType")
        if j.get("locationName"):
            r["location"] = j.get("locationName")
        if j.get("isListed") is False:
            r["unlisted"] = True
        out.append(r)
    return out


def _ashby_structured(comp_obj):
    """Ashby compensation object -> {min, max, currency, interval, tiers}
    spanning ALL Salary components, or None when no Salary component
    carries a value. Equity/commission components are ignored."""
    if not isinstance(comp_obj, dict):
        return None
    pools = list(comp_obj.get("summaryComponents") or [])
    tiers = 0
    for t in comp_obj.get("compensationTiers") or []:
        if isinstance(t, dict):
            tiers += 1
            pools.extend(t.get("components") or [])
    mins, maxs, ccy, interval = [], [], None, None
    for c in pools:
        if not isinstance(c, dict):
            continue
        if c.get("compensationType") != "Salary":
            continue
        if isinstance(c.get("minValue"), (int, float)):
            mins.append(c["minValue"])
        if isinstance(c.get("maxValue"), (int, float)):
            maxs.append(c["maxValue"])
        ccy = ccy or c.get("currencyCode")
        interval = interval or c.get("interval")
    if not mins and not maxs:
        return None
    return {"min": min(mins) if mins else None,
            "max": max(maxs) if maxs else None,
            "currency": ccy or "USD",
            "interval": interval or "",
            "tiers": tiers}

def p_workable(slug):
    d = fetch_with_policy(f"https://apply.workable.com/api/v1/widget/accounts/{slug}",
                          BLOCKED)
    out = []
    for j in d.get("jobs", []):
        out.append(rec("workable", slug, j.get("id") or j.get("shortcode"),
                       j.get("title"),
                       j.get("url") or j.get("application_url"),
                       j.get("published_on") or j.get("created_at"), None))
    return out

def p_smartrecruiters(slug):
    # Paginate to totalFound (added 2026-11-24, twice-daily improvement run 3):
    # the SR API reports totalFound while returning only `limit` records per
    # page — the old single limit=100 call silently truncated every large
    # employer (e.g. BoschGroup, Delivery Hero) to its first 100 postings,
    # so postings beyond page 1 were never seen, never queued, and a failed/
    # truncated page looked like a complete board. Cap: 10 pages / 1,000
    # postings per board per poll to bound poll time; boards above the cap
    # are still truncated but at 10x the old ceiling, and the cap is logged
    # in the parser comment for the next audit. Dedupe by posting id.
    out, seen_ids, offset, total = [], set(), 0, None
    while offset < 1000:
        d = fetch_with_policy(
            f"https://api.smartrecruiters.com/v1/companies/{slug}/postings"
            f"?limit=100&offset={offset}", BLOCKED)
        if total is None:
            total = d.get("totalFound")
        page = d.get("content", []) or []
        if not page:
            break
        for j in page:
            jid = j.get("id", "")
            if jid in seen_ids:
                continue
            seen_ids.add(jid)
            out.append(rec("smartrecruiters", slug, jid, j.get("name"),
                           f"https://jobs.smartrecruiters.com/{slug}/{jid}",
                           j.get("releasedDate"), None))
        if _page_all_seen("smartrecruiters", slug,
                          [j.get("id", "") for j in page]):
            break  # incremental short-circuit: rest of catalog is seen
        offset += len(page)
        if total is not None and offset >= total:
            break
        if len(page) < 100:
            break
    return out

# NEOGOV / GovernmentJobs.com (added Oct 25, 2026 — upgrade Adopt #1).
# Agency tenant pages (governmentjobs.com/careers/<slug>) are JS shells —
# nothing server-rendered to parse, and /careers/<slug>/jobs 404s. The
# server-rendered route is the global search:
#   https://www.governmentjobs.com/jobs?location=Utah[&page=N]
# (10 tiles/page, newest first; each tile carries data-job-id, a
# job-details-link title anchor, the organization, location, and a pay
# line). The numeric job ID is the dedup key, per the platform grammar.
# A posting's queue URL is its live global-search URL
# (/jobs/<id>-0/<title-slug>); the canonical tenant URL form is
# /careers/<agency>/jobs/<id>/<title-slug>.
# The "company" on a NEOGOV record is the posting's own organization
# (slugified), NOT the watchlist key — so the same posting found via two
# watchlist entries keys identically and dedupes within a run.
# Watchlist key -> organization substring filter (None = the whole Utah
# pool). "neogov-utah" is the State-of-Utah entry; its postings surface in
# the same statewide pool (the state posts under department and
# institution names), so it takes the full pool. "neogov-westvalleycity"
# takes only City of West Valley City postings from that pool.
NEOGOV_ORG_FILTER = {"neogov-utah": None,
                     "neogov-westvalleycity": "west valley"}
NEOGOV_MAX_PAGES = 25  # 10 tiles/page; the Utah pool was 193 on adoption

def _org_slug(org):
    return re.sub(r"[^a-z0-9]+", "-", (org or "").lower()).strip("-")

# Both NEOGOV watchlist entries scan the SAME statewide pool pages and
# differ only in their org filter — cache the raw page HTML per run so
# the pool is fetched once, not once per slug (2026-11-24 repair).
_NEOGOV_PAGE_CACHE = {}
_NEOGOV_CACHE_LOCK = threading.Lock()

def _neogov_page(url):
    with _NEOGOV_CACHE_LOCK:
        if url in _NEOGOV_PAGE_CACHE:
            return _NEOGOV_PAGE_CACHE[url]
    text = fetch_text_with_policy(url, BLOCKED)
    with _NEOGOV_CACHE_LOCK:
        _NEOGOV_PAGE_CACHE[url] = text
    return text

def p_neogov(slug):
    org_filter = NEOGOV_ORG_FILTER.get(slug)
    # Tiles carry data-job-id="<numeric>-<variant>": -0 is the public
    # listing, -1 the promotional/transfer variant of the same posting.
    # Key on the numeric ID; when both variants appear, the -0 URL wins.
    best = {}  # jid -> [variant, record]
    no_new_streak = 0
    for page in range(1, NEOGOV_MAX_PAGES + 1):
        if page == 1:
            url = "https://www.governmentjobs.com/jobs?location=Utah"
        else:
            url = (f"https://www.governmentjobs.com/jobs?page={page}"
                   "&location=Utah&isTransfer=False&isPromotional=False")
        html_text = _neogov_page(url)
        tiles = html_text.split('<li class="job-item"')
        page_new = 0
        page_seen_keys = set()
        for tile in tiles[1:]:
            m_id = re.search(r'data-job-id="(\d+)-(\d+)"', tile)
            m_a = re.search(
                r'class="job-details-link" href="(/jobs/\d+-\d+/[^"]+)">'
                r"([^<]+)</a>", tile)
            if not m_id or not m_a:
                continue
            jid, variant = m_id.group(1), int(m_id.group(2))
            m_org = re.search(r'job-organization">([^<]+)<', tile)
            org = html_lib.unescape(m_org.group(1)).strip() if m_org else ""
            if org_filter and org_filter not in org.lower():
                continue
            page_seen_keys.add(
                f"neogov:{_org_slug(org) or slug}:{jid}")
            if jid in best and best[jid][0] <= variant:
                continue  # already hold this variant or a better (-0) one
            title = html_lib.unescape(m_a.group(2)).strip()
            comp = None
            m_pay = re.search(
                r"(\$[\d,]+(?:\.\d{2})?(?:\s*-\s*\$[\d,]+(?:\.\d{2})?)?"
                r"\s*(?:Annually|Hourly))", tile)
            if m_pay and not m_pay.group(1).startswith("$0.00"):
                comp = m_pay.group(1)
            if jid not in best:
                page_new += 1
            best[jid] = [variant, rec(
                "neogov", _org_slug(org) or slug, jid, title,
                "https://www.governmentjobs.com" + m_a.group(1),
                None, comp)]
        # A page whose postings are ALL already in the seen snapshot
        # also counts toward the stop streak (2026-11-24 repair): on a
        # repeat poll the head pages are entirely seen, and the old
        # this-run-only "new" test walked all 25 pages every poll.
        if page_new == 0 or (page_seen_keys and all(
                k in SEEN_SNAPSHOT for k in page_seen_keys)):
            no_new_streak += 1
            if no_new_streak >= 2:
                break  # pool exhausted / pagination wrapped — stop
        else:
            no_new_streak = 0
    return [r for _, r in best.values()]

# ---------------- added Nov 15, 2026 (detect-coverage fix) ----------------
# Root cause found Nov 15: detect polled only 5 ATS types; whole platforms
# whose keyless feeds were verified live by probe cycles (Recruitee —
# CDI filed #840 from it; Breezy; Teamtailor; BambooHR; Personio) and the
# entire Workday CXS tenant set (workday_tenants.json, 22 tenants incl.
# big-bank boards) were invisible to this detector. Parsers below wire
# them in. Endpoint shapes per conorscode.github.io/ats-api-reference and
# live probes Nov 15, 2026.

def p_recruitee(slug):
    d = fetch_with_policy(f"https://{slug}.recruitee.com/api/offers/", BLOCKED)
    out = []
    for j in d.get("offers", []) if isinstance(d, dict) else []:
        out.append(rec("recruitee", slug, j.get("id"), j.get("title"),
                       j.get("careers_url") or j.get("careers_apply_url"),
                       j.get("published_at"), None))
    return out

def p_breezy(slug):
    d = fetch_with_policy(f"https://{slug}.breezy.hr/json", BLOCKED)
    out = []
    for j in d if isinstance(d, list) else []:
        loc = j.get("location") or {}
        loc_name = loc.get("name") if isinstance(loc, dict) else str(loc)
        out.append(rec("breezy", slug, j.get("id"), j.get("name"),
                       j.get("url"), j.get("published_date"), None))
        out[-1]["location"] = loc_name or ""
    return out

def p_teamtailor(slug):
    text = fetch_text_with_policy(f"https://{slug}.teamtailor.com/jobs.rss",
                                  BLOCKED)
    out = []
    for item in re.findall(r"<item>(.*?)</item>", text, re.S):
        m_t = re.search(r"<title>(?:<!\[CDATA\[)?(.*?)(?:\]\]>)?</title>",
                        item, re.S)
        m_l = re.search(r"<link>(.*?)</link>", item, re.S)
        m_d = re.search(r"<pubDate>(.*?)</pubDate>", item)
        if not m_t or not m_l:
            continue
        link = html_lib.unescape(m_l.group(1).strip())
        m_id = re.search(r"/jobs/(\d+)", link)
        out.append(rec("teamtailor", slug,
                       m_id.group(1) if m_id else link,
                       html_lib.unescape(m_t.group(1).strip()), link,
                       m_d.group(1) if m_d else None, None))
    return out

def p_bamboohr(slug):
    d = fetch_with_policy(f"https://{slug}.bamboohr.com/careers/list", BLOCKED)
    out = []
    for j in (d.get("result") or []) if isinstance(d, dict) else []:
        out.append(rec("bamboohr", slug, j.get("id"),
                       j.get("jobOpeningName"),
                       f"https://{slug}.bamboohr.com/careers/{j.get('id')}",
                       j.get("datePosted"), None))
    return out

def p_personio(slug):
    text = fetch_text_with_policy(
        f"https://{slug}.jobs.personio.de/xml?language=en", BLOCKED)
    out = []
    for pos in re.findall(r"<position>(.*?)</position>", text, re.S):
        m_id = re.search(r"<id>(\d+)</id>", pos)
        m_n = re.search(r"<name>(?:<!\[CDATA\[)?(.*?)(?:\]\]>)?</name>",
                        pos, re.S)
        m_c = re.search(r"<createdAt>(.*?)</createdAt>", pos)
        if not m_id or not m_n:
            continue
        jid = m_id.group(1)
        out.append(rec("personio", slug, jid,
                       html_lib.unescape(m_n.group(1).strip()),
                       f"https://{slug}.jobs.personio.de/job/{jid}",
                       m_c.group(1) if m_c else None, None))
    return out

# Pinpoint + Rippling ATS (added Nov 16, 2026 — fix-run: both expose keyless
# board feeds the detector never had; OpenWorks' SLC operations posting —
# filed #876 — lived on Rippling and was invisible to detect for 2 months).
def p_pinpoint(slug):
    d = fetch_with_policy(f"https://{slug}.pinpointhq.com/en/postings.json",
                          BLOCKED)
    out = []
    for j in d.get("data", []) if isinstance(d, dict) else []:
        out.append(rec("pinpoint", slug, j.get("id"), j.get("title"),
                       j.get("url") or f"https://{slug}.pinpointhq.com/postings/{j.get('id')}",
                       j.get("created_at") or j.get("published_at"), None))
    return out

def p_rippling(slug):
    d = fetch_with_policy(
        f"https://api.rippling.com/platform/api/ats/v1/board/{slug}/jobs",
        BLOCKED)
    out = []
    jobs = d if isinstance(d, list) else d.get("jobs", [])
    for j in jobs:
        loc = j.get("workLocation") or {}
        loc_name = loc.get("label") if isinstance(loc, dict) else str(loc)
        out.append(rec("rippling", slug, j.get("uuid"), j.get("name"),
                       j.get("url"), j.get("createdAt") or j.get("created_at"),
                       None))
        out[-1]["location"] = loc_name or ""
    return out

_WD_TENANTS = None

def _wd_tenants():
    global _WD_TENANTS
    if _WD_TENANTS is None:
        try:
            _WD_TENANTS = json.loads((HERE / "workday_tenants.json").read_text())
        except Exception:
            _WD_TENANTS = {}
    return _WD_TENANTS

def fetch_json_post(url, payload):
    # Read-only search POST (Workday CXS jobs list, Phenom widgets):
    # idempotent by construction, so the shared retry policy applies
    # exactly as for GETs (2026-11-30 run 1 — previously this path
    # had NO retry at all, so one IncompleteRead failed a whole
    # Workday tenant for the run; Nov 29 CXS sweep logged 4 tenant
    # errors on a 33-tenant pass and earlier polls hit 31-42%).
    def _once():
        req = urllib.request.Request(
            url, data=json.dumps(payload).encode(),
            headers={**UA, "Content-Type": "application/json"},
            method="POST")
        with urllib.request.urlopen(req, timeout=TIMEOUT) as r:
            return json.loads(r.read().decode("utf-8", "replace"))
    return _with_policy_call(_once, url, BLOCKED)

def _wd_detail_date(host, site, tenant, path):
    """Real posting date for one Workday job from its CXS detail
    endpoint (machinery fix 2026-12-01, item 5). Verified live on
    Centene 2026-12-01: the detail payload's postedOn is the SAME
    relative text as the list's ("Posted Today") — the absolute date
    is startDate ('2026-12-01' for a posting the list called "Posted
    Today"). Returns the ISO date string or None."""
    try:
        d = fetch_with_policy(
            f"https://{host}/wday/cxs/{tenant}/{site}{path}", BLOCKED)
        sd = (d.get("jobPostingInfo") or {}).get("startDate")
        if isinstance(sd, str) and re.match(r"^\d{4}-\d{2}-\d{2}", sd):
            return sd[:10]
    except Exception:
        pass
    return None


def p_workday(slug):
    # slug = tenant key in workday_tenants.json (host + site cached there).
    # macu is a CLOSED employer (never swept) — excluded even though a
    # tenant entry exists. CXS pages 20 at a time; cap 10 pages/tenant —
    # CXS returns newest-first for an empty search in practice, and the
    # seen-diff only needs the head of the board. postedOn is relative
    # text ("Posted Today") in BOTH the list and the detail payload, so
    # posted_at comes from the detail endpoint's startDate, fetched
    # for NEW ids only (item 5, 2026-12-01 — before this, every
    # Workday record carried posted_at=None and could not be
    # age-ranked). Enrichment follows the Phenom pattern: skipped on
    # a tenant's baseline poll (no seen keys yet — main() queues
    # nothing, so dates would be wasted fetches) and capped per poll.
    if slug == "macu":
        return []
    t = _wd_tenants().get(slug)
    if not t:
        raise HttpError(404)
    host, site = t["host"], t["site"]
    tenant = host.split(".")[0]
    tenant_seen = any(k.startswith(f"workday:{slug}:")
                      for k in SEEN_SNAPSHOT)
    out = []
    enriched = 0
    for offset in range(0, 200, 20):
        d = fetch_json_post(
            f"https://{host}/wday/cxs/{tenant}/{site}/jobs",
            {"appliedFacets": {}, "limit": 20, "offset": offset,
             "searchText": ""})
        postings = d.get("jobPostings") or []
        for j in postings:
            path = j.get("externalPath") or ""
            jid = path.rstrip("/").split("/")[-1] if path else ""
            posted = None
            if (tenant_seen and path and enriched < ENRICH_CAP
                    and f"workday:{slug}:{jid}" not in SEEN_SNAPSHOT):
                enriched += 1
                posted = _wd_detail_date(host, site, tenant, path)
            r = rec("workday", slug, jid, j.get("title"),
                    f"https://{host}/{site}{path}", posted, None)
            # Location capture (2026-11-30 diagnosis fix): the CXS list
            # payload carries locationsText (verified live on Centene:
            # "Remote-TX") and this parser discarded it, so every
            # Workday queue item arrived location-blind and lanes had
            # to JD-fetch one at a time — most dying as location kills
            # only after the fetch. Mirrors the Oracle fix at line ~741.
            r["location"] = j.get("locationsText") or ""
            out.append(r)
        if not postings or len(out) >= (d.get("total") or 0):
            break
        if _page_all_seen("workday", slug,
                          [(j.get("externalPath") or "").rstrip("/")
                           .split("/")[-1] for j in postings]):
            break  # incremental short-circuit: rest of board is seen
    return out

# Oracle Recruiting Cloud + Eightfold (added Nov 20, 2026 — coverage-
# expansion wiring run). Both are tenant-table platforms like Workday:
# the watchlist slug keys into a tenant JSON (oracle_tenants.json /
# eightfold_tenants.json). Feeds are the public ones the career sites
# themselves call. Pages are newest-first; caps follow the Workday
# precedent — the seen-diff only needs the head of the board.

_ORC_TENANTS = None

def _orc_tenants():
    global _ORC_TENANTS
    if _ORC_TENANTS is None:
        try:
            _ORC_TENANTS = json.loads((HERE / "oracle_tenants.json").read_text())
        except Exception:
            _ORC_TENANTS = {}
    return _ORC_TENANTS

def p_oracle_recruiting(slug):
    # slug = tenant key in oracle_tenants.json (host + siteNumber). An
    # unverified siteNumber silently serves a default site's jobs, so
    # every tenant's site was confirmed against recruitingCESites at
    # adoption (Nov 20, 2026). expand is mandatory; limit caps at 100
    # per page in practice; walk at most 5 pages (500 newest).
    t = _orc_tenants().get(slug)
    if not t:
        raise HttpError(404)
    host, site = t["host"], t["site"]
    out = []
    for offset in range(0, 500, 100):
        d = fetch_with_policy(
            f"https://{host}/hcmRestApi/resources/latest/"
            "recruitingCEJobRequisitions?onlyData=true"
            "&expand=requisitionList.secondaryLocations"
            f"&finder=findReqs;siteNumber={site},limit=100,"
            f"offset={offset},sortBy=POSTING_DATES_DESC", BLOCKED)
        items = d.get("items") or []
        if not items:
            break
        head = items[0]
        reqs = head.get("requisitionList") or []
        for j in reqs:
            jid = j.get("Id")
            r = rec(
                "oracle_recruiting", slug, jid, j.get("Title"),
                f"https://{host}/hcmUI/CandidateExperience/en/sites/"
                f"{site}/job/{jid}", j.get("PostedDate"), None)
            # Location + workplace (2026-11-29 rebuild): the Oracle list
            # payload DOES carry PrimaryLocation/Country and
            # WorkplaceType, but the parser dropped them, so queued
            # Oracle records carried location=null and lanes could not
            # geography-screen them (Marriott 26155976 queued blind and
            # was killed as "no-pay" when it is a Hong Kong posting).
            # The payload carries NO pay field at all — verified live
            # Nov 29, 2026 against the list payload AND the
            # recruitingCEJobRequisitionDetails ById payload — so
            # compensation=None here means "pay not in API", never
            # "pay not published"; main() flags it pay_unverified.
            loc_bits = [j.get("PrimaryLocation") or "",
                        j.get("PrimaryLocationCountry") or ""]
            for sl in j.get("secondaryLocations") or []:
                if isinstance(sl, dict):
                    nm = sl.get("LocationName") or sl.get("Name") or ""
                    if nm:
                        loc_bits.append(nm)
            loc = ", ".join(x for x in loc_bits if x)
            if loc:
                r["location"] = loc
            if j.get("WorkplaceType"):
                r["workplace_type"] = j.get("WorkplaceType")
            out.append(r)
        if not reqs or len(out) >= (head.get("TotalJobsCount") or 0):
            break
        if _page_all_seen("oracle_recruiting", slug,
                          [j.get("Id") for j in reqs]):
            break  # incremental short-circuit: rest of board is seen
    return out

_EF_TENANTS = None

def _ef_tenants():
    global _EF_TENANTS
    if _EF_TENANTS is None:
        try:
            _EF_TENANTS = json.loads((HERE / "eightfold_tenants.json").read_text())
        except Exception:
            _EF_TENANTS = {}
    return _EF_TENANTS

def p_eightfold(slug):
    # slug = tenant key in eightfold_tenants.json (subdomain + domain).
    # Primary route: pcsx search (10/page, data.count + data.positions).
    # Some tenants never enabled pcsx (403 "PCSX is not enabled") and
    # answer only the legacy apply/v2 feed (top-level count +
    # positions) — fall back to legacy per tenant. Both routes page
    # with start= in steps of 10; cap 10 pages (100 newest).
    t = _ef_tenants().get(slug)
    if not t:
        raise HttpError(404)
    sub, domain = t["subdomain"], t["domain"]
    base = f"https://{sub}.eightfold.ai"
    try:
        out = []
        for start in range(0, 100, 10):
            if start:
                # Eightfold rate-limits bursts (429/405 on rapid
                # paging, Nov 20 audit) — pace the pages.
                time.sleep(0.3 + random.random() * 0.4)
            d = fetch_with_policy(
                f"{base}/api/pcsx/search?domain={domain}"
                f"&query=&location=&start={start}", BLOCKED)
            data = d.get("data") or {}
            positions = data.get("positions") or []
            for j in positions:
                jid = j.get("id")
                out.append(rec(
                    "eightfold", slug, jid, j.get("name"),
                    base + (j.get("positionUrl")
                            or f"/careers/job/{jid}"),
                    j.get("postedTs"), None))
            if not positions or len(out) >= (data.get("count") or 0):
                break
            if _page_all_seen("eightfold", slug,
                              [j.get("id") for j in positions]):
                break  # incremental short-circuit: rest is seen
        return out
    except Exception:
        pass  # pcsx unavailable on this tenant — legacy route below
    out = []
    for start in range(0, 100, 10):
        if start:
            time.sleep(0.3 + random.random() * 0.4)
        d = fetch_with_policy(
            f"{base}/api/apply/v2/jobs?domain={domain}&start={start}",
            BLOCKED)
        positions = d.get("positions") or []
        for j in positions:
            jid = j.get("id")
            out.append(rec(
                "eightfold", slug, jid, j.get("name"),
                j.get("canonicalPositionUrl")
                or base + f"/careers/job/{jid}",
                j.get("t_update") or j.get("t_create"), None))
        if not positions or len(out) >= (d.get("count") or 0):
            break
        if _page_all_seen("eightfold", slug,
                          [j.get("id") for j in positions]):
            break  # incremental short-circuit: rest is seen
    return out

# Phenom CareerConnect (added Nov 26, 2026 — detection-gap fix: the
# family had NO poller and zero watchlist entries; ABS Kids P-100058,
# posted 2026-11-21, went unseen for 5 days until a manual dig).
# Tenant-table platform like Workday/Oracle: the watchlist slug keys
# into phenom_tenants.json (branded host + sitemap job-id regex).
# Primary route: the refineSearch widget the career sites themselves
# call — POST {host}/widgets, ddoKey=refineSearch, sorted by
# dateCreated desc (postedDate paging loses jobs; research-verified
# 2026-11-26). Fallback + tripwire: {host}/sitemap.xml job-URL diff;
# sitemap lastmod is NOT the posted date (P-100058: lastmod 11-16 vs
# datePosted 11-21), so unseen jobs are enriched from their own
# pages' JobPosting JSON-LD (exact title + datePosted), capped.

_PH_TENANTS = None

def _ph_tenants():
    global _PH_TENANTS
    if _PH_TENANTS is None:
        try:
            _PH_TENANTS = json.loads(
                (HERE / "phenom_tenants.json").read_text())
        except Exception:
            _PH_TENANTS = {}
    return _PH_TENANTS

def _phenom_widgets(host, slug):
    out = []
    for frm in range(0, 100, 25):
        d = fetch_json_post(
            f"https://{host}/widgets",
            {"ddoKey": "refineSearch", "jobs": True, "from": frm,
             "size": 25,
             "sort": {"order": "desc", "field": "dateCreated"}})
        data = (d.get("refineSearch") or {}).get("data") or {}
        jobs = data.get("jobs") or []
        for j in jobs:
            jid = j.get("jobId") or j.get("jobSeqNo")
            if not jid:
                continue
            out.append(rec(
                "phenom", slug, jid, j.get("title"),
                j.get("jobUrl") or j.get("applyUrl")
                or f"https://{host}/us/en/job/{jid}",
                j.get("dateCreated") or j.get("postedDate"), None))
        if not jobs or len(out) >= (data.get("totalHits") or 0):
            break
        if _page_all_seen("phenom", slug,
                          [j.get("jobId") or j.get("jobSeqNo")
                           for j in jobs]):
            break  # incremental short-circuit: rest is seen
    return out

def _phenom_ld(page):
    """(title, datePosted) from a Phenom job page's JobPosting JSON-LD."""
    for block in re.findall(
            r'<script[^>]*type="application/ld\+json"[^>]*>(.*?)</script>',
            page, re.S):
        if "JobPosting" not in block:
            continue
        tm = re.search(r'"title"\s*:\s*"([^"]+)"', block)
        dm = re.search(r'"datePosted"\s*:\s*"([^"]+)"', block)
        return (tm.group(1) if tm else None,
                dm.group(1) if dm else None)
    return None, None

def _phenom_sitemap(host, slug, id_re, enrich=True):
    text = fetch_text_with_policy(f"https://{host}/sitemap.xml", BLOCKED)
    if "<sitemapindex" in text:  # e.g. Humana: index -> child sitemaps
        children = re.findall(r"<loc>(https?://[^<]+)</loc>", text)[:8]
        text = ""
        for child in children:
            try:
                text += fetch_text_with_policy(child, BLOCKED)
            except Exception:
                continue
    pairs = []
    for m in re.finditer(
            r"<loc>(https?://[^<]+)</loc>\s*"
            r"(?:<lastmod>([^<]+)</lastmod>)?", text):
        url = m.group(1)
        im = re.search(id_re, url)
        if im:
            pairs.append((im.group(1), url, m.group(2)))
    # newest sitemap-lastmod first, so the enrichment cap is spent on
    # the freshest unseen jobs
    pairs.sort(key=lambda p: p[2] or "", reverse=True)
    # Adoption run (tenant has no seen keys at all): main() baselines
    # silently and queues nothing, so enrichment would be wasted page
    # fetches — skip it. In steady state genuinely-new jobs are few,
    # the cap never binds, and every new job (the only records whose
    # posted_at reaches the queue) carries its exact JSON-LD date.
    tenant_seen = any(k.startswith(f"phenom:{slug}:")
                      for k in SEEN_SNAPSHOT)
    out, enriched = [], 0
    for jid, url, lastmod in pairs:
        title, posted = None, lastmod
        if (enrich and tenant_seen
                and f"phenom:{slug}:{jid}" not in SEEN_SNAPSHOT
                and enriched < ENRICH_CAP):
            enriched += 1
            try:
                title, posted = _phenom_ld(
                    fetch_text_with_policy(url, BLOCKED))
                posted = posted or lastmod
            except Exception:
                pass
        if not title:  # provisional title from the URL slug
            # Prefer the title-slug segment (letters + hyphens) over
            # the trailing ID segment — tenants like CommonSpirit end
            # job URLs in a bare numeric ID, and an ID "title" can
            # never lane-match (audit fix 2026-12-02, D2 follow-on).
            _segs = [s for s in url.rstrip("/").split("/") if s]
            _slug = next(
                (s for s in reversed(_segs)
                 if "-" in s and any(c.isalpha() for c in s)),
                _segs[-1] if _segs else "")
            title = _slug.replace("-", " ")
        out.append(rec("phenom", slug, jid, title, url, posted, None))
    return out

def p_phenom(slug):
    t = _ph_tenants().get(slug)
    if not t:
        raise HttpError(404)
    host = t["host"]
    if t.get("route") == "sitemap":
        # Audit fix 2026-12-02 (D3): tenants whose widgets route is
        # dead (schwab: non-JSON after ~68s; fidelity: HTTP 403) go
        # straight to the sitemap with enrichment OFF — one fetch,
        # provisional slug titles, lastmod dates. The widgets attempt
        # used to burn the whole fetch deadline before the fallback
        # started, so these boards timed out on every poll and
        # produced zero detections.
        return _phenom_sitemap(host, slug, t["id_re"], enrich=False)
    try:
        out = _phenom_widgets(host, slug)
        if out:
            return out
    except Exception:
        pass  # widget route down — sitemap fallback below
    return _phenom_sitemap(host, slug, t["id_re"])

# ApplicantPro (added Nov 26, 2026 — same detection-gap fix: Utah
# city/county boards on ApplicantPro had no poller; Brigham City
# filing #697 carried an 11-day detection lag). No JSON board feed;
# the verified public route is the same sitemap + JSON-LD pattern as
# Phenom's fallback: {tenant}.applicantpro.com/sitemap.xml lists
# /jobs/<id>.html with per-job lastmod, and each job page carries
# JobPosting JSON-LD with the exact title + datePosted (verified on
# bcutah job 4281360: datePosted 2026-11-18). Tenant table:
# applicantpro_tenants.json (slug = subdomain).

_AP_TENANTS = None

def _ap_tenants():
    global _AP_TENANTS
    if _AP_TENANTS is None:
        try:
            _AP_TENANTS = json.loads(
                (HERE / "applicantpro_tenants.json").read_text())
        except Exception:
            _AP_TENANTS = {}
    return _AP_TENANTS

def p_applicantpro(slug):
    if slug not in _ap_tenants():
        raise HttpError(404)
    host = f"{slug}.applicantpro.com"
    text = fetch_text_with_policy(f"https://{host}/sitemap.xml", BLOCKED)
    # Silent-zero guard (2026-11-29 rebuild): bridgerland's sitemap.xml
    # 302-redirects to a notset.php error page ("You may have typed the
    # url incorrectly") — urllib follows the redirect, the regex finds
    # no job links, and the board silently yielded ZERO postings on
    # every poll with no error recorded (0 seen keys all-time while
    # sibling tenants carry their full sitemaps). A response that is
    # not a sitemap at all is a broken route, not an empty board:
    # raise so the failure census records it. A genuine <urlset> with
    # zero job links (northlogancity, verified Nov 29, 2026 — its
    # sitemap lists only department/classification pages) still
    # returns [] legitimately.
    if "<urlset" not in text and "<sitemapindex" not in text:
        raise ValueError(
            "applicantpro: sitemap route returned non-sitemap content "
            "(broken tenant route, e.g. redirect to error page)")
    pairs = []
    for m in re.finditer(
            r"<loc>(https?://[^<]+/jobs/(\d+)\.html)</loc>\s*"
            r"(?:<lastmod>([^<]+)</lastmod>)?", text):
        pairs.append((m.group(2), m.group(1), m.group(3)))
    pairs.sort(key=lambda p: p[2] or "", reverse=True)
    tenant_seen = any(k.startswith(f"applicantpro:{slug}:")
                      for k in SEEN_SNAPSHOT)
    out, enriched = [], 0
    for jid, url, lastmod in pairs:
        title, posted = None, lastmod
        if (tenant_seen
                and f"applicantpro:{slug}:{jid}" not in SEEN_SNAPSHOT
                and enriched < ENRICH_CAP):
            enriched += 1
            try:
                title, posted = _phenom_ld(
                    fetch_text_with_policy(url, BLOCKED))
                posted = posted or lastmod
            except Exception:
                pass
        out.append(rec("applicantpro", slug, jid, title or "", url,
                       posted, None))
    return out

# Red Rover K12 (added Nov 27, 2026 — twice-daily self-improvement run 2).
# Coverage audit Nov 27 rated EVERY Utah school district uncovered (no
# parser for any K-12 ATS). Red Rover boards are a Next.js app over a
# public, unauthenticated GraphQL API (api.redroverk12.com/graphql); the
# query below is the one the browse page itself sends, per the open-source
# career-ops provider (github.com/career-ops-hq/career-ops, providers/
# redrover.mjs, read Nov 27, 2026). Org IDs are digits-only and live in
# redrover_orgs.json (slug -> orgId), resolved live Nov 27, 2026 from the
# districts' own board pages: Cache County SD org 3761 (21 postings
# returned), Logan City SD org 3763 (8 open). Only PUBLIC postings count:
# internal-only rows carry no activePublicOnDateUtc and closed rows carry
# closedOnDateUtc — both are skipped, as an outside applicant cannot
# apply to them. The API is slow and variable (measured Nov 27, 2026:
# 7s, 19s, and two >30s reads within minutes vs the global 10s TIMEOUT),
# so this parser POSTs with its own 45s timeout; a slow poll lands in
# the failure census as TIMEOUT instead of blocking the run. hasMoreData=true means
# the board exceeds one response (500) with no known cursor — that
# raises, so the census records it instead of silently truncating.
_RR_ORGS = None
_RR_QUERY = ("query GetJobPostings($search: JobPostingSearchInput!) { "
             "jobSeekerSiteUnauthenticated { jobPostingSearch(search: "
             "$search) { results { id name organizationName location "
             "{ name } activePublicOnDateUtc closedOnDateUtc "
             "allowsRemote } hasMoreData } } }")

def _rr_orgs():
    global _RR_ORGS
    if _RR_ORGS is None:
        try:
            _RR_ORGS = json.loads((HERE / "redrover_orgs.json").read_text())
        except Exception:
            _RR_ORGS = {}
    return _RR_ORGS

def p_redrover(slug):
    org = _rr_orgs().get(slug)
    if not org:
        raise HttpError(404)
    host = "api.redroverk12.com"
    if _is_blocked(BLOCKED, host):
        raise HttpError(429)
    payload = {"operationName": "GetJobPostings",
               "variables": {"search": {"orgId": str(org), "searchTerm": "",
                                         "locationIds": [],
                                         "jobPostingCategoryIds": []}},
               "query": _RR_QUERY}
    # Read-only GraphQL query — idempotent, shared retry policy
    # applies (2026-11-30 run 1; previously no transient retry).
    def _rr_once():
        req = urllib.request.Request(
            f"https://{host}/graphql", data=json.dumps(payload).encode(),
            headers={**UA, "Content-Type": "application/json",
                     "Origin": "https://jobs.redroverk12.com"},
            method="POST")
        with urllib.request.urlopen(req, timeout=max(45, TIMEOUT)) as r:
            return json.loads(r.read().decode("utf-8", "replace"))
    d = _with_policy_call(_rr_once, f"https://{host}/graphql", BLOCKED)
    if isinstance(d, dict) and d.get("errors"):
        raise ValueError(f"redrover graphql: {d['errors'][0].get('message')}")
    search = ((d.get("data") or {}).get("jobSeekerSiteUnauthenticated")
              or {}).get("jobPostingSearch") or {}
    if search.get("hasMoreData"):
        raise ValueError("redrover: board exceeds one response (500)")
    out = []
    for j in search.get("results") or []:
        jid = str(j.get("id") or "")
        if not jid.isdigit() or not j.get("name"):
            continue
        if not j.get("activePublicOnDateUtc") or j.get("closedOnDateUtc"):
            continue  # internal-only or closed
        r = rec("redrover", slug, jid, j.get("name"),
                f"https://jobs.redroverk12.com/org/{org}/opening/{jid}",
                j.get("activePublicOnDateUtc"), None)
        loc = (j.get("location") or {}).get("name") or ""
        org_name = j.get("organizationName") or ""
        r["location"] = " - ".join(x for x in (loc, org_name) if x)
        out.append(r)
    return out

# iCIMS (added 2026-12-01, machinery fix item 2 — the family was
# browser-sweep-only, i.e. hours of detection lag, despite the report
# verifying a machine route). No public read API exists (developer
# APIs are partner-authenticated only), so the route is sitemap
# polling: {host}/sitemap.xml lists /jobs/{id}/{title}/job URLs with
# per-job <lastmod>. lastmod is NOT the posting date (the Phenom
# lesson), so NEW ids are enriched from their own pages: the outer
# page is a branded shell whose job content (incl. JobPosting
# JSON-LD) loads in an iframe at the same URL + "?in_iframe=1"
# (verified live on SLCo job 43327, 2026-12-01). Tenant table:
# icims_tenants.json (slug -> branded host).

_ICIMS_TENANTS = None

def _icims_tenants():
    global _ICIMS_TENANTS
    if _ICIMS_TENANTS is None:
        try:
            _ICIMS_TENANTS = json.loads(
                (HERE / "icims_tenants.json").read_text())
        except Exception:
            _ICIMS_TENANTS = {}
    return _ICIMS_TENANTS

def p_icims(slug):
    t = _icims_tenants().get(slug)
    if not t:
        raise HttpError(404)
    host = t["host"]
    text = fetch_text_with_policy(f"https://{host}/sitemap.xml", BLOCKED)
    if "<sitemapindex" in text:  # index -> child sitemaps
        children = re.findall(r"<loc>(https?://[^<]+)</loc>", text)[:8]
        text = ""
        for child in children:
            try:
                text += fetch_text_with_policy(child, BLOCKED)
            except Exception:
                continue
    # Silent-zero guard (ApplicantPro precedent): a response that is
    # not a sitemap at all is a broken route, not an empty board.
    if "<urlset" not in text and "<sitemapindex" not in text:
        raise ValueError(
            "icims: sitemap route returned non-sitemap content "
            "(broken tenant route)")
    pairs = []
    for m in re.finditer(
            r"<loc>(https?://[^<]+/jobs/(\d+)/[^<]+)</loc>\s*"
            r"(?:<lastmod>([^<]+)</lastmod>)?", text):
        pairs.append((m.group(2), m.group(1), m.group(3)))
    pairs.sort(key=lambda p: p[2] or "", reverse=True)
    tenant_seen = any(k.startswith(f"icims:{slug}:")
                      for k in SEEN_SNAPSHOT)
    out, enriched = [], 0
    for jid, url, lastmod in pairs:
        title, posted = None, lastmod
        if (tenant_seen and f"icims:{slug}:{jid}" not in SEEN_SNAPSHOT
                and enriched < ENRICH_CAP):
            enriched += 1
            try:
                title, posted = _phenom_ld(fetch_text_with_policy(
                    url + "?in_iframe=1", BLOCKED))
                posted = posted or lastmod
            except Exception:
                pass
        if not title:  # provisional title from the URL slug segment
            seg = url.rstrip("/").split("/")
            title = seg[-2].replace("-", " ") if len(seg) >= 2 else ""
        out.append(rec("icims", slug, jid, title, url, posted, None))
    return out

# JazzHR / Taleo / SuccessFactors (added 2026-12-01, machinery fix
# item 2 — routes verified live in parser-route-verification-
# 2026-12-01.md). All three are HTML families with no JSON list API.
# FETCH: applytojob.com is unreachable via urllib through this VM's
# proxy (IncompleteRead(0 bytes) on every attempt, verified
# 2026-12-01) while the requests library honours the proxy env and
# returns the full body — so these families fetch via
# _fetch_text_requests, which reuses the shared retry/429 policy by
# translating requests' outcomes into urllib-shaped exceptions.

def _fetch_text_requests(url, blocked_hosts, timeout=None):
    import requests
    if timeout is None:
        timeout = max(TIMEOUT + 10, 25)  # tracks the adaptive TIMEOUT

    def _once():
        try:
            r = requests.get(url, headers=UA, timeout=timeout)
        except requests.exceptions.RequestException as e:
            raise urllib.error.URLError(str(e))
        if r.status_code >= 400:
            raise urllib.error.HTTPError(
                url, r.status_code, r.reason, r.headers, None)
        return r.text

    try:
        return _with_policy_call(_once, url, blocked_hosts)
    except urllib.error.HTTPError as e:
        raise HttpError(e.code)


def p_jazzhr(slug):
    # Board HTML at {slug}.applytojob.com/apply lists every job as
    # /apply/{hashId}/{Title-Slug}. NEVER the official XML feed —
    # JazzHR's own help says it is generated once per day and "NOT
    # designed for real-time display". Dates come from each NEW job's
    # detail page JobPosting JSON-LD (date-only format, e.g.
    # "2026-11-20"); _phenom_ld selects the JobPosting block among
    # the page's JSON-LD blocks (an Organization block precedes it).
    text = _fetch_text_requests(
        f"https://{slug}.applytojob.com/apply", BLOCKED)
    pairs, seen_ids = [], set()
    for m in re.finditer(
            r'href="(https?://' + re.escape(slug) +
            r'\.applytojob\.com)?(/apply/([A-Za-z0-9]+)/[^"]*)"', text):
        jid, path = m.group(3), m.group(2)
        if jid not in seen_ids:
            seen_ids.add(jid)
            pairs.append((jid, "https://" + slug + ".applytojob.com"
                          + path))
    if not pairs and len(text) < 2000:
        raise ValueError(
            "jazzhr: board page is a shell (no job links, "
            f"{len(text)} bytes) — blocked or moved board")
    tenant_seen = any(k.startswith(f"jazzhr:{slug}:")
                      for k in SEEN_SNAPSHOT)
    out, enriched = [], 0
    for jid, url in pairs:
        title, posted = None, None
        if (tenant_seen and f"jazzhr:{slug}:{jid}" not in SEEN_SNAPSHOT
                and enriched < ENRICH_CAP):
            enriched += 1
            try:
                title, posted = _phenom_ld(
                    _fetch_text_requests(url, BLOCKED))
            except Exception:
                pass
        if not title:  # provisional title from the URL slug segment
            title = url.rstrip("/").split("/")[-1].replace("-", " ")
        out.append(rec("jazzhr", slug, jid, title, url, posted, None))
    return out

_TALEO_TENANTS = None

def _taleo_tenants():
    global _TALEO_TENANTS
    if _TALEO_TENANTS is None:
        try:
            _TALEO_TENANTS = json.loads(
                (HERE / "taleo_tenants.json").read_text())
        except Exception:
            _TALEO_TENANTS = {}
    return _TALEO_TENANTS

def p_taleo(slug):
    # Section sitemap: {host}/careersection/sitemap.jss?portalCode=
    # {section} — a <urlset> of jobdetail.ftl?job={id} URLs with NO
    # <lastmod> (verified on Temple, 2026-12-01: 95 locs, 0 lastmod),
    # so detection is pure ID-diff and dates/titles for NEW ids come
    # from the detail page (JobPosting JSON-LD when present, else the
    # page <title>). NEVER the official RSS — Oracle's own guidebook
    # documents a 24h server-side cache on it.
    t = _taleo_tenants().get(slug)
    if not t:
        raise HttpError(404)
    host, section = t["host"], t["section"]
    text = _fetch_text_requests(
        f"https://{host}/careersection/sitemap.jss"
        f"?portalCode={section}&lang=en", BLOCKED)
    if "<urlset" not in text and "<sitemapindex" not in text:
        raise ValueError(
            "taleo: sitemap route returned non-sitemap content "
            "(broken tenant route)")
    pairs, seen_ids = [], set()
    for m in re.finditer(
            r"<loc>\s*(https?://[^<]*?jobdetail\.ftl\?job=(\d+)[^<]*?)"
            r"\s*</loc>", text):
        url = html_lib.unescape(m.group(1))
        jid = m.group(2)
        if jid not in seen_ids:
            seen_ids.add(jid)
            pairs.append((jid, url))
    tenant_seen = any(k.startswith(f"taleo:{slug}:")
                      for k in SEEN_SNAPSHOT)
    out, enriched = [], 0
    for jid, url in pairs:
        title, posted = "", None
        if (tenant_seen and f"taleo:{slug}:{jid}" not in SEEN_SNAPSHOT
                and enriched < ENRICH_CAP):
            enriched += 1
            try:
                page = _fetch_text_requests(url, BLOCKED)
                title, posted = _phenom_ld(page)
                if not title:
                    tm = re.search(r"<title>([^<]+)</title>", page)
                    if tm:
                        title = html_lib.unescape(tm.group(1)).split(
                            "|")[0].split(" - ")[0].strip()
            except Exception:
                pass
        out.append(rec("taleo", slug, jid, title, url, posted, None))
    return out

_SF_TENANTS = None

def _sf_tenants():
    global _SF_TENANTS
    if _SF_TENANTS is None:
        try:
            _SF_TENANTS = json.loads(
                (HERE / "successfactors_tenants.json").read_text())
        except Exception:
            _SF_TENANTS = {}
    return _SF_TENANTS

def _sf_microdata_date(page):
    """SuccessFactors detail pages carry schema.org microdata, not
    JSON-LD: <meta itemprop="datePosted" content="Tue Dec 01
    08:00:00 UTC 2026"> — a Java-style date. Parse to ISO or None."""
    m = re.search(r'itemprop="datePosted"\s+content="([^"]+)"', page)
    if not m:
        return None
    from datetime import datetime as _dt
    for fmt in ("%a %b %d %H:%M:%S %Z %Y", "%a %b %d %H:%M:%S %z %Y"):
        try:
            return _dt.strptime(m.group(1), fmt).replace(
                tzinfo=timezone.utc).isoformat()
        except ValueError:
            continue
    return None

def p_successfactors(slug):
    # CSB surface: GET {host}/tile-search-results/?startrow=N returns
    # an HTML fragment of <li class="job-tile job-id-{reqId}"> tiles
    # whose job hrefs are /{brand}/job/{slug}/{reqId}/ (verified on
    # Vail Resorts, 2026-12-01 — no cookie priming needed there; some
    # CSB tenants return a tiny shell without a /search/ prime, so a
    # sub-200-byte first fragment is retried once via a primed
    # session). Dates: detail-page microdata for NEW ids only.
    t = _sf_tenants().get(slug)
    if not t:
        raise HttpError(404)
    host = t["host"]
    base = f"https://{host}"
    jobs = {}  # reqid -> (title, url)

    def _sf_page(startrow):
        return _fetch_text_requests(
            f"{base}/tile-search-results/?startrow={startrow}", BLOCKED)

    def _sf_absorb(frag):
        """Extract (page_ids, tile_count) from one fragment, merging
        new jobs into the jobs dict."""
        tiles = re.findall(r'<li class="job-tile[^>]*>(.*?)</li>',
                           frag, re.S)
        page_ids = []
        for tile in tiles:
            m_id = re.search(r"job-id-(\d+)", tile)
            m_a = re.search(
                r'href="(/[^"]*/job/[^"]*/(\d+)/)"[^>]*>([^<]*)</a>',
                tile)
            if m_a:
                jid = m_a.group(2)
                title = html_lib.unescape(m_a.group(3)).strip()
                jobs.setdefault(jid, (title, base + m_a.group(1)))
                page_ids.append(jid)
            elif m_id:
                page_ids.append(m_id.group(1))
        return page_ids, len(tiles)

    # Pagination: page 0 alone first (its tile count IS the tenant's
    # page size), then the remaining head pages in ONE parallel batch
    # — total cost ~2 egress latencies. The sequential version needed
    # ~11 sequential fetches on Vail and DeadlineTimeout'd 18 straight
    # polls (2026-12-01): a board that never finishes a fetch never
    # baselines. Head cap 100 (the fragment's head is the freshest
    # inventory — Vail's first tile was a same-day posting; the
    # seen-diff only needs the head, Workday precedent).
    frag = _sf_page(0)
    if len(frag) < 200:
        # Tiny shell — prime /search/ for a session cookie, retry.
        try:
            import requests
            with requests.Session() as s:
                s.get(f"{base}/search/", headers=UA,
                      timeout=max(TIMEOUT + 10, 25))
                r = s.get(f"{base}/tile-search-results/?startrow=0",
                          headers=UA, timeout=max(TIMEOUT + 10, 25))
                if r.status_code < 400 and len(r.text) >= len(frag):
                    frag = r.text
        except Exception:
            pass
        if len(frag) < 200:
            raise ValueError(
                "successfactors: tile fragment is a shell "
                f"({len(frag)} bytes) even after /search/ prime")
    page_ids, page_size = _sf_absorb(frag)
    # Depth adapts to the poll's fetch deadline: the hot poll (150s)
    # takes page 0 only — one egress latency — because a deeper walk
    # under full-pool contention DeadlineTimeout'd 26 straight polls
    # and the board never baselined at all. The head page carries the
    # freshest postings, which is what the hot tier exists to catch;
    # the full poll (280s) walks the head 100.
    head_cap = 100 if FETCH_DEADLINE >= 280 else (page_size or 25)
    if page_size and not _page_all_seen("successfactors", slug,
                                         page_ids):
        offsets = list(range(page_size, head_cap, page_size))[:3]
        if offsets:
            from concurrent.futures import ThreadPoolExecutor as _TPE
            with _TPE(max_workers=len(offsets)) as _ex:
                for frag_n in _ex.map(_sf_page, offsets):
                    ids_n, n_tiles = _sf_absorb(frag_n)
                    if not n_tiles or _page_all_seen(
                            "successfactors", slug, ids_n):
                        break
    tenant_seen = any(k.startswith(f"successfactors:{slug}:")
                      for k in SEEN_SNAPSHOT)
    out, enriched = [], 0
    for jid, (title, url) in jobs.items():
        posted = None
        if (tenant_seen
                and f"successfactors:{slug}:{jid}" not in SEEN_SNAPSHOT
                and enriched < ENRICH_CAP):
            enriched += 1
            try:
                posted = _sf_microdata_date(
                    _fetch_text_requests(url, BLOCKED))
            except Exception:
                pass
        out.append(rec("successfactors", slug, jid, title, url,
                       posted, None))
    return out

PARSERS = {"greenhouse": p_greenhouse, "lever": p_lever, "ashby": p_ashby,
           "workable": p_workable, "smartrecruiters": p_smartrecruiters,
           "neogov": p_neogov, "recruitee": p_recruitee, "breezy": p_breezy,
           "teamtailor": p_teamtailor, "bamboohr": p_bamboohr,
           "personio": p_personio, "workday": p_workday,
           "pinpoint": p_pinpoint, "rippling": p_rippling,
           "oracle_recruiting": p_oracle_recruiting,
           "eightfold": p_eightfold, "phenom": p_phenom,
           "applicantpro": p_applicantpro, "redrover": p_redrover,
           "icims": p_icims, "jazzhr": p_jazzhr, "taleo": p_taleo,
           "successfactors": p_successfactors}
BLOCKED = set()  # hosts that returned 429 this run
BLOCKED_LOCK = threading.Lock()  # guards BLOCKED under parallel fetching

# Cross-run 429 cooldowns (machinery fix 2026-12-01, item 4): a 429's
# Retry-After used to die with the run — BLOCKED above is per-run
# memory, so the next poll 10 minutes later re-hit a host that had
# asked for hours of quiet (the Workable/Cloudflare lockout class:
# anecdotal Retry-After up to ~11h; a rate-limited family is a blind
# family). Cooldowns now persist in host_cooldowns.json and
# _is_blocked consults them in every later run. Only an explicit
# Retry-After is persisted — no invented backoff durations.
COOLDOWN_FILE = HERE / "host_cooldowns.json"
_COOLDOWNS = None  # host -> epoch seconds, lazy-loaded


def _cooldown_until(host):
    global _COOLDOWNS
    if _COOLDOWNS is None:
        _COOLDOWNS = {}
        try:
            if COOLDOWN_FILE.exists():
                _d = json.loads(COOLDOWN_FILE.read_text())
                if isinstance(_d, dict):
                    _COOLDOWNS = {k: float(v) for k, v in _d.items()
                                   if isinstance(v, (int, float))}
        except Exception:
            _COOLDOWNS = {}
    return _COOLDOWNS.get(host, 0)


def _record_cooldown(host, headers):
    """Persist a 429's Retry-After (seconds or HTTP-date) for host.
    Best-effort: a failed write never breaks the poll."""
    if headers is None:
        return
    ra = headers.get("Retry-After")
    if not ra:
        return
    try:
        ra = str(ra).strip()
        if ra.isdigit():
            until = time.time() + int(ra)
        else:
            from email.utils import parsedate_to_datetime
            until = parsedate_to_datetime(ra).timestamp()
    except Exception:
        return
    until = min(until, time.time() + 24 * 3600)  # cap: 24h
    if until <= time.time():
        return
    with BLOCKED_LOCK:
        store = {}
        try:
            if COOLDOWN_FILE.exists():
                _d = json.loads(COOLDOWN_FILE.read_text())
                if isinstance(_d, dict):
                    store = _d
        except Exception:
            store = {}
        store[host] = until
        if _is_workday_host(host):
            # Per-IP family limit: the Retry-After applies to every
            # Workday host, so persist it under the family key too.
            store[WORKDAY_FAMILY_KEY] = until
        try:
            tmp = COOLDOWN_FILE.with_suffix(".tmp")
            tmp.write_text(json.dumps(store))
            tmp.replace(COOLDOWN_FILE)
        except Exception:
            pass
        if _COOLDOWNS is not None:
            _COOLDOWNS[host] = until
            if _is_workday_host(host):
                _COOLDOWNS[WORKDAY_FAMILY_KEY] = until


def _is_workday_host(host):
    """Workday rate-limits per client IP across ALL its hosts
    (practitioner scale test, dev.to Nov 2026: spreading requests over
    tenant subdomains did not help — 633 failures vs 891; one shared
    limiter for every Workday host cut failures 796 -> 14). A 429 from
    any Workday host therefore blocks the whole family, not one host.
    Added 2026-12-02 self-improvement run 2: the Dec 2 audit showed
    pg/pnc/r1rcm/imh/capitalone Workday tenants 429ing in rotation all
    day while per-host blocking let the next tenant re-trigger it."""
    h = (host or "").lower()
    return h.endswith(".myworkdayjobs.com") or h.endswith(".myworkdaysite.com") \
        or h == "myworkdayjobs.com" or h == "myworkdaysite.com"


WORKDAY_FAMILY_KEY = "__family:workday__"

# Per-ATS concurrency caps (2026-12-03 self-improvement run 1): the
# global fetch pool (up to 96 workers) let one ATS family occupy
# dozens of concurrent slots. Practitioner scale test (dev.to,
# 20,000 boards, Dec 2026): Greenhouse 429'd 306 boards at 48
# parallel from cloud egress; Workable 429'd 145/160 at 16 parallel
# and 415/542 at ~5/s from cloud. Pace each platform separately.
# Caps: workable 8, workday 8, greenhouse/ashby/lever/smartrecruiters
# 16, all other families 24. A capped family queues on its semaphore
# inside the worker instead of hammering the platform; other
# families keep their slots.
ATS_CONCURRENCY_CAPS = {"workable": 8, "workday": 8, "greenhouse": 16,
                        "ashby": 16, "lever": 16, "smartrecruiters": 16}
ATS_DEFAULT_CAP = 24
_ATS_SEMS = {}
_ATS_SEMS_LOCK = threading.Lock()


def _ats_sem(ats):
    with _ATS_SEMS_LOCK:
        sem = _ATS_SEMS.get(ats)
        if sem is None:
            sem = threading.Semaphore(
                ATS_CONCURRENCY_CAPS.get(ats, ATS_DEFAULT_CAP))
            _ATS_SEMS[ats] = sem
        return sem


def _is_blocked(blocked_hosts, host):
    with BLOCKED_LOCK:
        if host in blocked_hosts:
            return True
        if _is_workday_host(host) and WORKDAY_FAMILY_KEY in blocked_hosts:
            return True
    if _cooldown_until(host) > time.time():
        return True
    if _is_workday_host(host) and _cooldown_until(WORKDAY_FAMILY_KEY) > time.time():
        return True
    return False

def _mark_blocked(blocked_hosts, host):
    with BLOCKED_LOCK:
        blocked_hosts.add(host)
        if _is_workday_host(host):
            blocked_hosts.add(WORKDAY_FAMILY_KEY)

def lane_match(title):
    t = (title or "").lower()
    return any(k in t for k in LANE_KEYS)

LOCK_FILE = HERE / "fast_detect.lock"
_lock_fh = None

def acquire_lock(timeout_s=120, retry_s=5):
    """Serialize detector runs (cron + manual + worker re-runs overlap and
    were clobbering fast_seen.json / fresh_queue.json — a fresh item was
    lost on 2026-10-16 ~18:17). Non-blocking flock with a bounded retry
    loop (~120s): a second run waits briefly for the holder, then reads
    the fresh state the first run wrote. If the lock stays busy past the
    bound, return False so main() exits cleanly (code 0) instead of
    hanging until its exec wrapper kills it — three lanes invoke this
    script against the same queue files, and unbounded lock waits were
    a proven source of run timeouts (retool, 2026-11-18)."""
    global _lock_fh
    _lock_fh = open(LOCK_FILE, "w")
    deadline = time.monotonic() + timeout_s
    while True:
        try:
            fcntl.flock(_lock_fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
            return True
        except OSError:
            if time.monotonic() >= deadline:
                print("LOCK_BUSY — skipping poll, queue unchanged")
                return False
            time.sleep(retry_s)


def release_lock():
    """Release the run flock acquired by acquire_lock()."""
    global _lock_fh
    if _lock_fh is not None:
        try:
            fcntl.flock(_lock_fh, fcntl.LOCK_UN)
            _lock_fh.close()
        except OSError:
            pass
        _lock_fh = None


def _probe_latency(boards):
    """75th-percentile live latency (seconds) of up to 12
    representative board endpoints, measured concurrently at run
    start (2026-12-01 latency fix). p75, not the median: egress
    latency on this VM swings 3s<->24s within minutes, and a
    median-of-6 snapshot under-provisioned a whole run (probe read
    3.1s, the run then lived at ~20s and deadline-starved). An HTTP
    error still counts — the server answered, so the round-trip
    latency is real; only transport failures are dropped. Returns
    None when no probe answered at all."""
    urls = []
    for slug, ats in boards.items():
        if ats == "greenhouse":
            urls.append(f"https://boards-api.greenhouse.io/v1/boards/"
                        f"{slug}/jobs?pay_transparency=true")
        elif ats == "ashby":
            urls.append(f"https://api.ashbyhq.com/posting-api/job-board/"
                        f"{slug}?includeCompensation=true")
        elif ats == "lever":
            urls.append(f"https://api.lever.co/v0/postings/{slug}?mode=json")
        if len(urls) >= 12:
            break
    if not urls:
        return None

    def _one(u):
        t0 = time.monotonic()
        try:
            req = urllib.request.Request(u, headers=UA)
            with urllib.request.urlopen(req, timeout=60) as r:
                r.read()
            return time.monotonic() - t0
        except urllib.error.HTTPError:
            return time.monotonic() - t0
        except Exception:
            return None

    times = []
    with ThreadPoolExecutor(max_workers=len(urls)) as ex:
        for t in ex.map(_one, urls):
            if t is not None:
                times.append(t)
    if not times:
        return None
    times.sort()
    return times[min(len(times) - 1, int(len(times) * 0.75))]


def main():
    watch = json.loads(WATCH_FILE.read_text())
    boards = {slug: ats for slug, ats in watch.items()
              if ats in PARSERS}  # confirmed-live Tier-A only (non-null)
    # Audit fix 2026-12-02 (D1): watchlist entries whose ATS value has
    # no parser used to be dropped SILENTLY — 83 boards (58 "builtin",
    # 23 unresolved, 1 "gh" alias) were counted as covered while no
    # code path could ever fetch them. They are now named on every
    # run: printed, and persisted to dropped_boards.json so the
    # coverage census can never again mistake them for polled boards.
    # Routing for them lives in browser-sweep-boards.md until each
    # slug's real ATS tenant is resolved.
    _dropped = {slug: ats for slug, ats in watch.items()
                if ats not in PARSERS}
    if _dropped:
        print(f"fast_detect: DROPPED (no parser for ATS value): "
              f"{len(_dropped)} boards: "
              + ", ".join(f"{s}={a}" for s, a in
                          sorted(_dropped.items())))
        try:
            (HERE / "dropped_boards.json").write_text(json.dumps(
                {"stamp": now_iso(), "count": len(_dropped),
                 "boards": _dropped}, indent=1))
        except Exception:
            pass
    if "--hot" in sys.argv:
        # Hot-tier poll (Nov 26, 2026 cadence fix): restrict to
        # hot_boards.json — Utah-local / government / behavioral-
        # health / train-to-hire boards + every board that produced
        # a filing in the last 30 days. Small enough to finish in
        # ~1 minute so a 5-minute cron cadence yields minute-level
        # detection on the boards that matter; the full watchlist
        # stays on the 10-minute long-tail poll.
        try:
            hot = json.loads((HERE / "hot_boards.json").read_text())
            boards = {s: a for s, a in boards.items() if s in hot}
        except Exception:
            pass

    # Off-VM: no kill filter here. dedup-claims.md / canonical-register.md
    # live on the VM; offvm_pull.py applies fast_detect's exact filter
    # (dead req ids + lane match + queue_filter prescreen) at pull time.
    prescreen_kills = {}
    prescreen_lines = []

    polled, errors, new_queued, total_seen_now = 0, 0, 0, 0
    stamp = now_iso()

    # Seen snapshot for the parsers' incremental short-circuiting
    # (2026-11-24 timeout repair). Read-only; the merge phase below
    # re-reads the authoritative state under the flock.
    global SEEN_SNAPSHOT
    try:
        if SEEN_FILE.exists():
            _raw = json.loads(SEEN_FILE.read_text())
            SEEN_SNAPSHOT = (set(_raw.keys()) if isinstance(_raw, dict)
                             else set(_raw))
    except Exception:
        SEEN_SNAPSHOT = set()

    # Fetch phase (parallel, NO run flock — lock-contention split,
    # 2026-11-23): network fetches are the bottleneck and can run for
    # minutes; holding the flock across them starved every other lane
    # invoking this script (LOCK_BUSY losses). Parsers are pure apart
    # from the shared BLOCKED set (guarded by BLOCKED_LOCK above).
    # Results are staged in memory; the flock is taken only for the
    # merge phase below.
    # Deadline (2026-11-24 timeout repair): wait() bounded by
    # FETCH_DEADLINE_S, then merge whatever completed. The old loop
    # blocked on EVERY future, so one slow tail (or aggregate fetch
    # time past the caller's 420s timeout) killed the run and every
    # fetched result with it. Unfinished boards join `failed`: they
    # count as errors, keep their prior seen state, and re-poll next
    # run. Workers raised 12 -> 24 for the larger per-board cost
    # (SmartRecruiters full pagination, Nov 24).
    def _fetch(item):
        slug, ats = item
        _CURRENT_SLUG.set(slug)  # validator attribution (D7 fix)
        _sem = _ats_sem(ats)
        _sem.acquire()
        try:
            return slug, PARSERS[ats](slug)
        except NotModified:
            # 304: board unchanged since the run that stored its
            # validator — postings are all in seen already; the merge
            # counts the board polled, queues nothing, records no
            # error (machinery fix 2026-12-01, item 1).
            not_modified.add(slug)
            return slug, None
        finally:
            _sem.release()

    fetched = {}
    failed = set()
    not_modified = set()
    fail_reasons = {}  # slug -> "ExcType:detail" (2026-11-27: was discarded)
    pool = None  # created after the latency probe sizes it (below)
    # Fetch-order rotation (2026-11-27, from the first live failure
    # census): 143 of 150 failures were DeadlineTimeout and EVERY one
    # sat at watchlist positions 515-718 — submitting in dict order
    # starved the same alphabetical tail (r-z slugs) on every poll;
    # those boards effectively never completed a poll. Shuffling the
    # submission order each run rotates which boards the 240s deadline
    # can strand. The merge phase below iterates boards.items()
    # independently and is order-insensitive (fetched/failed lookups).
    _fetch_items = list(boards.items())
    random.shuffle(_fetch_items)
    # Wrapper-safe fetch deadline (2026-11-30 diagnosis fix): the hot
    # poll's cron wrapper is timeout 240 — the SAME 240 as the old fetch
    # deadline — so any hot run whose fetch phase used the full deadline
    # was killed by the wrapper (EXIT 124, no output) BEFORE the merge
    # could write anything: four hot runs died exactly that way on
    # 2026-11-30 (12:18, 13:28, 13:58, 14:18), losing every find. The
    # full poll (420s wrapper) died the same way at 12:25 when fetch
    # 240 + lock wait + merge overran it. Deadlines now leave the merge
    # phase real room inside each wrapper: hot 150s, full 210s.
    # Full-poll deadline raised 210 -> 280 on 2026-12-01 (latency
    # fix): the 420s wrapper still leaves ~2 minutes for probe +
    # merge after a 280s fetch phase.
    fetch_deadline_s = 150 if "--hot" in sys.argv else 280
    # Adaptive budgets (2026-12-01 latency fix): probe live latency,
    # then scale the per-request TIMEOUT and the pool width to it.
    # Requests on this egress carry a near-fixed latency (measured
    # ~20s on 2026-12-01, invariant to response size and to
    # concurrency up to 48), so throughput is workers/latency: the
    # width is sized so boards x latency fits the fetch deadline with
    # 50% headroom for multi-page parsers and the one transient retry.
    global TIMEOUT, ENRICH_CAP, ENABLE_VALIDATORS, FETCH_DEADLINE
    FETCH_DEADLINE = fetch_deadline_s
    ENABLE_VALIDATORS = True  # conditional polling (item 1, 2026-12-01)
    _lat = _probe_latency(boards)
    # Sizing latency carries an 8s floor: probe snapshots read as low
    # as 3.1s while the run itself lived at ~20s (2026-12-01
    # verification run 2) — sizing to the raw snapshot starved it.
    _lat_eff = max(_lat if _lat else 6.0, 8.0)
    # Timeout floor 30s: in the concurrent-lane test two polls'
    # combined load pushed real latency past the 25s the probe had
    # sized for, and every urlopen-timeout board burned 2x TIMEOUT
    # of pool time on its one retry (135 URLError boards in that
    # run). 30s floor halves that failure mode at small cost.
    # Cap 90 -> 45 and multiplier 2.5 -> 1.5 (2026-12-02 starvation
    # repair): at the 18:33 run's probe p75 of 31.2s the old formula
    # set TIMEOUT=83s, so one hung board burned up to ~166s (timeout
    # + its transient retry) of one worker against a 280s fetch
    # deadline, while the pool arithmetic (1,127 boards / 80 workers
    # x ~31s ≈ 434s of work) already exceeded the deadline — 804
    # boards ended as DeadlineTimeout. 45s stays above the probed
    # p75 in every observed run while bounding worst-case burn;
    # timeouts are no longer retried (see _with_policy_call).
    TIMEOUT = max(30, min(45, int(_lat_eff * 1.5) + 5))
    ENRICH_CAP = max(5, min(30, int(180 / _lat_eff)))
    # Width cap 80 (2026-12-01 verification): sweep testing showed
    # the egress resetting connections at 128 concurrent (93 errors
    # on a 527-board sweep) while <=48 ran clean; 80 balances the
    # fetch deadline against that reset ceiling, and the deadline
    # merge commits whatever finished regardless. Floor is 48 on
    # full-size polls: at the old 24 floor a mid-run latency rise
    # (probe 3.1s, run ~20s) capped throughput below the board count
    # and 309 boards deadline-starved (verification run 2).
    # Cap raised 80 -> 96 (2026-12-02 starvation repair): still below
    # the 128-concurrent reset point, and with the 45s timeout cap +
    # no timeout-retry the extra width goes to boards that answer,
    # not to longer hangs.
    _workers = max(48 if len(boards) >= 400 else 24, min(96, math.ceil(
        len(boards) * _lat_eff * 1.5 / fetch_deadline_s)))
    print(f"fast_detect probe: latency_p75="
          f"{('%.1fs' % _lat) if _lat else 'n/a'} timeout={TIMEOUT}s "
          f"workers={_workers} boards={len(boards)} "
          f"deadline={fetch_deadline_s}s enrich_cap={ENRICH_CAP}")
    pool = ThreadPoolExecutor(max_workers=_workers)
    try:
        futures = {pool.submit(_fetch, item): item[0]
                   for item in _fetch_items}
        done, not_done = wait(futures, timeout=fetch_deadline_s)
        for fut in done:
            slug = futures[fut]
            try:
                _, postings = fut.result()
                fetched[slug] = postings
            except Exception as e:
                failed.add(slug)
                _code = getattr(e, "code", None)
                fail_reasons[slug] = (
                    f"HTTP{_code}" if _code else
                    f"{type(e).__name__}:{str(e)[:80]}")
        for fut in not_done:
            failed.add(futures[fut])
            fail_reasons[futures[fut]] = "DeadlineTimeout"
            fut.cancel()
    finally:
        pool.shutdown(wait=False, cancel_futures=True)

    # Merge phase: take the flock BRIEFLY and re-read seen/queue fresh
    # under it, so the merge applies to the newest on-disk state — a
    # concurrent run's writes are never clobbered by stale in-memory
    # copies. Same seen diffing, per-platform baselining, lane matching,
    # and kill-filter queue appends as the old serialized loop.
    try:
        first_run = not SEEN_FILE.exists()
        seen = {}
        if not first_run:
            raw = json.loads(SEEN_FILE.read_text())
            seen = raw if isinstance(raw, dict) else {k: None for k in raw}
        queue = []
        if QUEUE_FILE.exists():
            queue = json.loads(QUEUE_FILE.read_text())
        queued_keys = {e.get("key") for e in queue}

        # Per-platform baseline: a platform with zero keys in the loaded
        # seen set (e.g. NEOGOV on its adoption day) baselines silently
        # on its first poll — its current inventory is recorded as seen,
        # nothing is queued — exactly like the first-ever run, but scoped
        # to that platform. Established platforms (keys present) are
        # unaffected.
        platforms_seen = {k.split(":", 1)[0] for k in seen}

        new_entries = []
        for slug, ats in boards.items():
            polled += 1
            baseline = first_run or ats not in platforms_seen
            if slug in failed:
                errors += 1
                continue
            if slug in not_modified:
                continue  # 304 — unchanged; nothing to diff or queue
            postings = fetched[slug]
            for p in postings:
                total_seen_now += 1
                if p["key"] in seen:
                    continue
                if not baseline and not (p.get("title") or "").strip():
                    # Audit fix 2026-12-02 (D5): ApplicantPro/Taleo
                    # emit title="" for postings past the enrichment
                    # cap. A title-less record can never lane-match,
                    # and marking it seen here buried it permanently
                    # (enrichment only targets keys absent from the
                    # seen snapshot). Leave it UNSEEN: the next poll
                    # re-runs the parser, the key is still absent from
                    # the snapshot, and enrichment gets its turn. The
                    # baseline exception matters: adoption polls skip
                    # enrichment by design (every record is title-less),
                    # so baselining must still mark them seen or a new
                    # board could never reach steady state.
                    continue
                seen[p["key"]] = stamp
                if baseline:
                    continue  # baseline silently, queue nothing
                if p["key"] not in queued_keys:
                    new_entries.append({
                        "key": p["key"], "company": p["company"],
                        "employer": p["company"],
                        "title": p["title"], "url": p["url"],
                        "req_id": p["req_id"],
                        "posting_id": p["req_id"], "ats": p["ats"],
                        "detected_at": stamp, "first_seen_utc": stamp,
                        "posted_at": p["posted_at"],
                        "compensation": p["compensation"],
                        "comp_structured": p.get("comp_structured"),
                        "workplace_type": p.get("workplace_type"),
                        "location": p.get("location"),
                        "unlisted": bool(p.get("unlisted")),
                        # pay_unverified: same definition as fast_detect
                        # (comp empty on a family whose payload carries
                        # no pay field) — informational for pull-side
                        # screening; never a kill by itself.
                        "pay_unverified": bool(
                            p["compensation"] is None
                            and p.get("comp_structured") is None
                            and ats not in ("lever", "ashby", "neogov")),
                    })
                    queued_keys.add(p["key"])
                    new_queued += 1

        # Failure census (2026-11-27): persist per-board failure reasons
        # with consecutive-failure counts, under the same flock. Boards
        # that succeeded this run are cleared. detect_health.py reads
        # this file; a board at >=3 consecutive HTTP404/410 is a
        # dead-board candidate (moved/closed ATS tenant), not a
        # transient error — the class that hid ABS Kids' Phenom gap.
        try:
            prior_err = {}
            if ERRORS_FILE.exists():
                prior_err = json.loads(ERRORS_FILE.read_text())
                if not isinstance(prior_err, dict):
                    prior_err = {}
            # Preserve census entries for boards THIS run did not poll
            # (2026-12-01 race fix): the hot poll (115 boards) and the
            # full poll (651 boards) merge into the same file, and the
            # old rebuild-from-this-run's-failures clobbered the other
            # lane's records wholesale — resetting consecutive counts
            # (bridgerland showed consecutive=2 against 977 total
            # failures) and corrupting downstream ledger reads (the
            # 2026-12-01 08:09 incident: 219 poll errors vs 4 recorded).
            new_err = {s: e for s, e in prior_err.items()
                       if s not in boards}
            for slug in failed:
                prev = prior_err.get(slug) or {}
                same = prev.get("reason") == fail_reasons.get(slug)
                new_err[slug] = {
                    "ats": boards.get(slug),
                    "reason": fail_reasons.get(slug, "Unknown"),
                    "consecutive": (prev.get("consecutive", 0) + 1
                                    if same else 1),
                    "total_failures": prev.get("total_failures", 0) + 1,
                    "first_failed": (prev.get("first_failed")
                                     if same else stamp),
                    "last_failed": stamp,
                }
            etmp = ERRORS_FILE.with_suffix(".tmp")
            etmp.write_text(json.dumps(new_err, indent=1))
            etmp.replace(ERRORS_FILE)
        except Exception:
            pass

        tmp = SEEN_FILE.with_suffix(".tmp")
        tmp.write_text(json.dumps(seen))
        tmp.replace(SEEN_FILE)
        # Validators persist ONLY now that the seen state they vouch
        # for is on disk (item 1 safety invariant, 2026-12-01) — and
        # only for boards that merged or 304'd this run (D7 fix,
        # 2026-12-02): deadline-killed boards' captures are discarded.
        try:
            flush_validators(set(fetched) | not_modified)
        except Exception:
            pass
        if new_queued:
            with open(FINDS_FILE, "a") as _ff:
                for _e in new_entries:
                    _ff.write(json.dumps(_e) + "\n")
        try:
            LAST_RUN_FILE.parent.mkdir(parents=True, exist_ok=True)
            LAST_RUN_FILE.write_text(json.dumps({
                "run_at": stamp,
                "mode": "hot" if "--hot" in sys.argv else "full",
                "boards_polled": polled, "errors": errors,
                "not_modified": len(not_modified),
                "new_finds": new_queued, "seen_total": len(seen),
                "baseline": bool(first_run),
                "error_breakdown": {
                    _r.split(":")[0]: sum(
                        1 for _x in fail_reasons.values()
                        if _x.split(":")[0] == _r.split(":")[0])
                    for _r in fail_reasons.values()},
            }, indent=1))
        except Exception:
            pass
        # Pre-screen kills: one PRESCREEN-KILL line each in dedup-claims.md
        # (still under the flock) — countable by reason via grep, and the
        # terminal marker keeps future polls from re-queueing them.
        if prescreen_lines:
            try:
                with open(HERE / "dedup-claims.md", "a") as _f:
                    _f.write("\n".join(prescreen_lines) + "\n")
            except Exception:
                pass
    finally:
        pass

    tag = f" baseline={total_seen_now} (first run)" if first_run else ""
    _breakdown = {}
    for _r in fail_reasons.values():
        _k = _r.split(":")[0]
        _breakdown[_k] = _breakdown.get(_k, 0) + 1
    print(f"poll_offvm: boards_polled={polled} errors={errors} "
          f"not_modified={len(not_modified)} "
          f"new_finds={new_queued} seen_total={len(seen)}{tag} "
          f"error_breakdown={_breakdown} prescreen_kills={prescreen_kills}")

if __name__ == "__main__":
    main()
    # Hang-on-exit repair (2026-12-02): pool threads still blocked in
    # urlopen on deadline-killed boards are non-daemon, and the
    # interpreter's atexit executor join kept the process alive past
    # the cron wrapper — most full polls on 2026-12-02 printed their
    # summary and were then killed at the wrapper timeout (EXIT 124),
    # holding CPU/connections against the next overlapping poll. All
    # writes (seen / queue / errors / validators) are complete and on
    # disk before main() returns, so exit hard instead of joining
    # stuck fetch threads.
    import os as _os
    sys.stdout.flush()
    _os._exit(0)
