# job-detect-backup — off-VM co-primary job-posting poller

Lever M1 from BRAIN's finding research (2026-12-03): BRAIN's VM egress
to ATS job boards degrades for hours at a time (Dec 3, 2026: up to
1,140 of 1,144 boards timing out in a single local poll), starving the
filing pipeline. This repo runs the same detection machinery on
GitHub's network as a **co-primary** alongside the local
`fast_detect.py` — not a cold standby.

## How it works

- `poll_offvm.py` is a standalone port of `fast_detect.py`'s
  fetch/diff machinery (same parsers, same stable key
  `ats:company:jobId`, same per-platform baseline semantics).
- `.github/workflows/poll-hot.yml` polls the hot tier
  (`hot_boards.json`, ~139 boards) every 15 minutes at odd minutes.
- `.github/workflows/poll-full.yml` polls the full watchlist
  (`watchlist.json`, ~1,226 boards) every 6 hours — the full list is
  too heavy for the 15-minute cadence (see minutes note below).
- Each run commits back: `seen.json` (diff state), `finds.jsonl`
  (append-only, one JSON object per NEW posting: ats, employer,
  posting_id, title, location, url, comp, detected_at UTC),
  `results/last_run.json` (per-run status), plus the ETag/cooldown/
  error-census state files.
- The first run baselines silently (records current inventory as
  seen, emits nothing), exactly like fast_detect's first run.
- On the VM, `~/workspace/job-scout/offvm_pull.py` fetches
  `finds.jsonl` through the GitHub connector, applies fast_detect's
  exact kill filter (dead req ids from dedup-claims.md +
  canonical-register.md, lane-keyword match, queue_filter prescreen),
  runs a cheap Groq screen over the survivors, and appends the
  passers to `fresh_queue.json` in fast_detect's exact entry format —
  deduped against `fast_seen.json` and the live queue under
  fast_detect's own flock, so tandem running can never double-queue.

## Why the Groq screen runs at pull time, not in this workflow

The screening tier was designed to run inside Actions, but BRAIN's
Groq API key is held in Muse's credential store behind a surrogate
handle — the raw key value cannot be retrieved by any tool, so it
cannot be written into a repo Actions secret. The screen therefore
runs in `offvm_pull.py` on the VM (Groq calls work fine from the VM;
only ATS board egress is degraded). Every queued entry carries its
`groq_screen` verdict, also logged to `offvm_screened.jsonl` on the VM.

## Minutes note (private repo)

GitHub's free plan includes 2,000 Actions minutes/month for private
repos. Estimated use at the cadences above: hot ~2-3 min/run x 96/day
plus full ~10-15 min/run x 4/day ≈ 250-430 min/day — that exhausts a
free private quota in under a week. Options if minutes run out: flip
this repo public (public repos get unlimited standard-runner minutes;
this repo contains only public job-posting data — no credentials, no
personal data), upgrade the plan, or thin the hot cadence. The
scheduled workflows also auto-disable after 60 days of repo
inactivity; the bot's own result commits count as activity.

## Manual run

Actions → poll-hot → Run workflow, or update `trigger.txt` and push
(poll-hot also runs on pushes that touch `trigger.txt`).
