#!/usr/bin/env python3
"""External dead man's switch checker for the job-scout sweep stack.

Runs on GitHub Actions (jadebronco/hello-world,
.github/workflows/heartbeat-watch.yml) — infrastructure that does not
share fate with the sweep VM. The daemon and the verifier ping unique
webhook.site token URLs (see heartbeat-config.json on the VM) ONLY
after a validated cycle/check. This script reads each token's latest
recorded request from the webhook.site API and fails (exit 1 ->
workflow failure -> GitHub emails the repo owner) when a component's
last ping is older than its window (~2x its ping cadence) or missing.

Windows: daemon 20h (~2x its ~10h full cycle), verifier 2.5h (~2x its
hourly cadence). The "test" entry exists only for the 2026-12-12
miss-detection proof and is removed after it.
"""
import json
import sys
import urllib.request
from datetime import datetime, timezone

TOKENS = {
    "daemon":   {"token": "f57154e2-7ec0-4e49-bfd0-ded769327d3b",
                 "window_s": 20 * 3600},
    "verifier": {"token": "1e2e9ffc-014b-4392-92de-2daf98412826",
                 "window_s": 9000},
    "test":     {"token": "bb223c68-70ba-43af-8ddd-658ddeead001",
                 "window_s": 180},
}


def latest_ping(token):
    url = (f"https://webhook.site/token/{token}/requests"
           f"?sorting=newest")
    req = urllib.request.Request(url, headers={"Accept": "application/json"})
    with urllib.request.urlopen(req, timeout=20) as r:
        data = json.loads(r.read().decode("utf-8", "replace"))
    rows = data.get("data") or []
    if not rows:
        return None
    ts = rows[0].get("created_at")
    return datetime.strptime(ts, "%Y-%m-%d %H:%M:%S").replace(
        tzinfo=timezone.utc)


def main():
    now = datetime.now(timezone.utc)
    stale = []
    lines = []
    for name, cfg in TOKENS.items():
        try:
            last = latest_ping(cfg["token"])
        except Exception as e:
            lines.append(f"{name}: ERROR reading ping log ({e})")
            stale.append(name)
            continue
        if last is None:
            lines.append(f"{name}: NO PING EVER RECORDED — STALE")
            stale.append(name)
            continue
        age = (now - last).total_seconds()
        ok = age <= cfg["window_s"]
        lines.append(
            f"{name}: last ping {last.isoformat()} "
            f"({age/3600:.2f}h ago, window {cfg['window_s']/3600:.2f}h) "
            f"— {'OK' if ok else 'STALE'}")
        if not ok:
            stale.append(name)
    print("\n".join(lines))
    if stale:
        print(f"DEAD MAN'S SWITCH TRIPPED: {', '.join(stale)}")
        return 1
    print("All heartbeats within window.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
