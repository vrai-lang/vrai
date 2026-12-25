"""Scan the current run without retaining or replaying any job output."""
import os
import re
import subprocess
import sys
import time
from collections.abc import Iterable

# The prefix survives URL quoting. Match encoded copies as well as bare
# credentials. Neither the old nor the current secret is needed for scanning.
TOKEN = re.compile(rb"(?i:\bjog(?:_|%5f|(?:-|%2d)(?=[a-z0-9_-]{28}))[a-z0-9._~+/=-]{16,})|am9n[XL][A-Za-z0-9_+/=-]{20,}")
# A Bash substring expansion uses a colon too, but isn't a header.
FIELD = re.compile(rb"(?<!\x24\{)\b(JOG_TOKEN|TURBO_TOKEN|NX_SELF_HOSTED_REMOTE_CACHE_ACCESS_TOKEN|"
                   rb"SCCACHE_WEBDAV_TOKEN|CCACHE_REMOTE_STORAGE)[:=]\s*(\S+)")
BEARER = re.compile(rb"(?i)\b(?:bearer(?:\s+|%20)|bearer-token=)[a-z0-9_~+/.-]{16,}")

# GitHub answers 503 for a minute or so at a time. These waits add up to two minutes.
DELAYS = (0, 2, 4, 8, 16, 30, 30, 30)


def findings(lines: Iterable[bytes]):
    for number, line in enumerate(lines, 1):
        field = FIELD.search(line)
        if TOKEN.search(line) or BEARER.search(line) or (
            field and b"***" not in field[2] and not field[2].startswith((b"$", b'"$', b"'$"))
        ):
            yield number, field[1].decode() if field else "JOG_TOKEN"


def scan(job: int) -> bool:
    # Download individual job logs. A run archive may not exist while this
    # job is running. Never pass a redirect URL or raw log to diagnostics.
    for delay in DELAYS:
        time.sleep(delay)
        with subprocess.Popen(
            ["gh", "api", "--allow-escape-sequences", f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/jobs/{job}/logs"],
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        ) as proc:
            failed = False
            for number, name in findings(proc.stdout):
                print(f"job {job} line {number} {name}")
                failed = True
            if proc.wait() == 0:
                return not failed
    print(f"job {job} log unavailable", file=sys.stderr)
    return False


def completed_jobs() -> list[int] | None:
    run = os.environ["GITHUB_RUN_ID"]
    endpoint = f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{run}/jobs?per_page=100"
    for delay in DELAYS:
        time.sleep(delay)
        # A failed request can have printed some pages: take only a whole answer.
        result = subprocess.run([
            "gh", "api", "--paginate", endpoint, "--jq",
            '.jobs[] | select(.status == "completed" and .conclusion != "skipped") | .id',
        ], stdout=subprocess.PIPE, text=True)
        if result.returncode == 0:
            return [int(job) for job in result.stdout.splitlines()]
    print("job list unavailable", file=sys.stderr)
    return None


def main() -> int:
    jobs = completed_jobs()
    if jobs is None:
        return 1
    if not jobs:
        print("No completed jobs to scan", file=sys.stderr)
        return 1
    results = [scan(job) for job in jobs]
    print(f"Scanned {len(results)} job logs")
    return int(not all(results))


if __name__ == "__main__":
    sys.exit(main())
