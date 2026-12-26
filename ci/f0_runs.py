"""Coordinate f0 feedback. Never infer a dispatch's request from its mode or job matrix."""
import json
import os
import re
import subprocess
import sys
from collections.abc import Iterator

WORKFLOW = "workflows/f0-proofs.yml/runs"
FRONT = "formal/experimental/f0/frontend/"
# Keep the old push inputs, including v11_rank (general, progress and auto).
# Do not exclude *.md: review packets include pinned files.
ROOTS = (".github/actions/lean/", ".github/actions/f0-", ".github/workflows/f0-proofs.yml",
         "ci/f0_", "formal/Surface/", "formal/experimental/f0/", "formal/experimental/semantics/",
         "formal/experimental/scope/", "formal/experimental/f0029/", "spock/.cargo/", "spock/Cargo.",
         "spock/rust-toolchain.toml", "spock/crates/spock_check/", "spock/crates/spock_engine/", "spock/crates/spock_ir/", "spock/crates/spock_syntax/",
         "spock/crates/spock_types/", "spock/examples/", "spock/specs/")
# Only f0-cli and f0-baseline run these. These guides describe the hosted commands.
UNUSED = (FRONT + "cli/", FRONT + "ledger/")
GUIDES = {FRONT + directory + "/README.md" for directory in ("v11_sym", "v11_sym/origin", "v11_progress", "v11_past")}


def relevant(path: str) -> bool:
    return path.startswith(ROOTS) and not path.startswith(UNUSED) and path not in GUIDES


def api(endpoint: str) -> dict:
    # A transient API timeout must not routinely turn a duplicate into a full build.
    command = ["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/{endpoint}"]
    try:
        return json.loads(subprocess.check_output(command, timeout=10))
    except subprocess.SubprocessError:
        return json.loads(subprocess.check_output(command, timeout=20))


def pages(endpoint: str, field: str) -> Iterator[dict]:
    page = 1
    while True:
        items = api(f"{endpoint}{'&' if '?' in endpoint else '?'}per_page=100&page={page}")[field]
        yield from items
        if len(items) < 100:
            return
        page += 1


def scheduled(number: int, head: str) -> bool:
    previous = next((r for r in pages(f"actions/{WORKFLOW}?event=schedule&branch=main", "workflow_runs")
                     if r["run_number"] < number), None)
    if previous is None:
        return True
    base = previous["head_sha"]
    if head == base:
        return False
    # A rewritten history or GitHub's 300-file cutoff cannot establish an irrelevant diff.
    diff = api(f"compare/{base}...{head}")
    files = diff["files"]
    return (diff["status"] != "ahead" or len(files) >= 300 or
            any(relevant(f["filename"]) or relevant(f.get("previous_filename", "")) for f in files))


def supersede(number: int, marker: str) -> None:
    # Groups are case insensitive and unordered. Compare the full case-sensitive digest
    # published in the job name. If the older job starts last, it cancels itself.
    if not re.fullmatch(r"request [0-9a-f]{64}", marker):
        raise ValueError("no request key")
    branch = os.environ["GITHUB_REF_NAME"]
    mine = int(os.environ["GITHUB_RUN_ID"])
    active = list(pages(f"actions/{WORKFLOW}?event=workflow_dispatch&status=in_progress", "workflow_runs"))
    for run in active:
        other = run["id"]
        if (other == mine or run["head_branch"] != branch or run["run_attempt"] != 1
                or run["event"] != "workflow_dispatch" or run["status"] != "in_progress"):
            continue
        jobs = list(pages(f"actions/runs/{other}/attempts/1/jobs", "jobs"))
        # A cancelled run stays in progress during its final scan.
        if any(j["conclusion"] == "cancelled" for j in jobs):
            continue
        if not any(j["name"] == marker and j["conclusion"] != "skipped" for j in jobs):
            continue
        older = other if run["run_number"] < number else mine
        # A rerun may have started since the list was returned.
        now = api(f"actions/runs/{older}")
        if now["run_attempt"] == 1 and now["status"] == "in_progress":
            result = subprocess.run(["gh", "run", "cancel", str(older), "--repo", os.environ["GITHUB_REPOSITORY"]])
            if result.returncode:
                print(f"::warning::Could not cancel dispatch {older}")
            else:
                print(f"Superseded dispatch {older}", flush=True)


if __name__ == "__main__":
    n = int(os.environ["GITHUB_RUN_NUMBER"])
    try:
        if sys.argv[1] == "schedule":
            with open(os.environ["GITHUB_OUTPUT"], "a") as out:
                print(f"prove={str(scheduled(n, os.environ['GITHUB_SHA'])).lower()}", file=out)
        elif sys.argv[1] == "supersede":
            if os.environ["GITHUB_RUN_ATTEMPT"] == "1":
                supersede(n, "request " + os.environ["WORK_KEY"])
        else:
            raise SystemExit("unknown operation")
    except (subprocess.SubprocessError, KeyError, ValueError):
        print("::warning::Could not establish redundant work, continuing the checks")
        if sys.argv[1] == "schedule":
            with open(os.environ["GITHUB_OUTPUT"], "a") as out:
                print("prove=true", file=out)
