"""Bind merge-queue fragment reuse to a real build on the group's exact base.

The full recipe runs without the prose omitted from its key. All other Git
entries, including the workflow's pinned image, both toolchains, CI scripts,
Rust sources and the refusal inventory, are inputs. Only GitHub's own job
records for Gate on main or its queue count. Never trust artifact names,
branch writers, PR runs, or a previous skip. Gate loads this policy from
the immutable queue base and checks the selected run again in required.

The only omitted inputs are regular 100644 design files (docs/FNNNN-*.md),
direct docs/research/*.md notes with the conservative names in PROSE, and
isolated F0 frontend experimental files (formal/experimental/f0/** and
spock/crates/spock/src/source_certificate.rs) in OMITTED_NON_INPUT.
Require UTF-8, no NUL, no LFS pointer and no Git attributes at that revision.
All other Markdown, including Rust imports and review records, stays in the
key and checkout. Removing or renaming omitted files also forces a fresh build.
Sparse checkout removes worktree files, but Git objects remain available.
Before reading an excluded file (including via Git), narrow PROSE or OMITTED_NON_INPUT.
"""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


PROSE = re.compile(rb"docs/(?:F[0-9]{4}-|research/)[a-z0-9][a-z0-9-]*\.md")
OMITTED_NON_INPUT = re.compile(
    rb"(?:formal/experimental/f0/[A-Za-z0-9._/-]+|spock/crates/spock/src/source_certificate\.rs)"
)
COMPLETE = "Check complete experimental fragment"


def plain_prose(revision: str, path: bytes, blob: bytes) -> bool:
    # Check the committed attributes, even when comparing a different checkout.
    if subprocess.check_output(["git", "check-attr", f"--source={revision}", "-z", "--all", "--", path]):
        return False
    data = subprocess.check_output(["git", "cat-file", "blob", blob])
    if b"\0" in data or data.startswith(b"version https://git-lfs.github.com/spec/"):
        return False
    try:
        data.decode("utf-8")
    except UnicodeDecodeError:
        return False
    return True


def inputs(revision: str) -> tuple[str, set[bytes]]:
    entries = subprocess.check_output(
        ["git", "ls-tree", "-rz", "--full-tree", revision])
    digest = hashlib.sha256(b"fragment v2\0")
    prose = set()
    for entry in entries.split(b"\0"):
        if not entry:
            continue
        metadata, path = entry.split(b"\t", 1)
        if (metadata.startswith(b"100644 blob ")
                and (PROSE.fullmatch(path) or OMITTED_NON_INPUT.fullmatch(path))
                and plain_prose(revision, path, metadata.split()[2])):
            prose.add(path)
        else:
            digest.update(entry + b"\0")
    return digest.hexdigest(), prose


def prepare() -> None:
    """Only in a fresh hosted fragment checkout. A new prose import must fail."""
    key, prose = inputs("HEAD")
    patterns = [b"/*", *(b"!/" + path for path in sorted(prose))]
    subprocess.run(["git", "sparse-checkout", "set", "--no-cone", "--stdin"],
                   input=b"\n".join(patterns) + b"\n", check=True)
    if any(os.path.lexists(path) for path in prose):
        raise ValueError("prose visible to fragment build")
    print(f"Fragment inputs {key}, omitted {len(prose)} prose files")


def api(path: str) -> dict:
    return json.loads(subprocess.check_output(
        ["gh", "api", f"repos/{os.environ['GITHUB_REPOSITORY']}/actions/{path}"],
        timeout=10))


def passed(base: str, expected_run: int | None) -> int | None:
    repo = os.environ["GITHUB_REPOSITORY"]
    if expected_run is None:
        runs = api(f"workflows/gate.yml/runs?head_sha={base}&status=success&per_page=10")["workflow_runs"]
    else:
        runs = [api(f"runs/{expected_run}")]
    for run in runs:
        if expected_run is not None and run["id"] != expected_run:
            continue
        if not (run["repository"]["full_name"] == run["head_repository"]["full_name"] == repo
                and run["path"] == ".github/workflows/gate.yml"
                and run["head_sha"] == base and run["status"] == "completed"
                and run["conclusion"] == "success"
                and ((run["event"] == "push" and run["head_branch"] == "main")
                     or (run["event"] == "merge_group"
                         and run["head_branch"].startswith("gh-readonly-queue/main/")))):
            continue
        run_id = run["id"]
        jobs = api(f"runs/{run_id}/jobs?per_page=100")
        for job in jobs["jobs"]:
            if (job["name"] == "fragment / build" and job["head_sha"] == base
                    and job["run_id"] == run_id and job["run_attempt"] == run["run_attempt"]
                    and job["status"] == "completed" and job["conclusion"] == "success"
                    and any(step["name"] == COMPLETE and step["conclusion"] == "success"
                            for step in job["steps"])):
                return run_id
    return None


def reuse(base: str, head: str, expected_run: int | None = None) -> str:
    if not all(re.fullmatch("[0-9a-f]{40}", sha) for sha in (base, head)):
        return ""
    if subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip() != head:
        return ""
    subprocess.run(["git", "merge-base", "--is-ancestor", base, head], check=True)
    before, old = inputs(base)
    after, new = inputs(head)
    # Treat deletions (including the source of a rename) conservatively.
    if before != after or not old <= new:
        return ""
    run = passed(base, expected_run)
    if run is None:
        return ""
    print(f"Fragment inputs {after} passed at {base} in Gate run {run}, reusing for {head}")
    return f"{base}:{head}:{run}"


if __name__ == "__main__":
    if sys.argv[1:] == ["prepare"]:
        prepare()
    elif len(sys.argv) == 3 and sys.argv[1] == "verify":
        proof = sys.argv[2]
        base, head = os.environ["BASE"], os.environ["GITHUB_SHA"]
        run_id = proof.rsplit(":", 1)[-1]
        if (not re.fullmatch("[1-9][0-9]*", run_id)
                or reuse(base, head, int(run_id)) != proof):
            sys.exit("No matching verified fragment build for this queue group")
    elif sys.argv[1:] == ["lookup"]:
        try:
            proof = reuse(os.environ["BASE"], os.environ["GITHUB_SHA"])
        except (OSError, ValueError, KeyError, TypeError, AttributeError, subprocess.SubprocessError) as exc:
            print(f"Fragment lookup unavailable ({type(exc).__name__}), rebuilding")
            proof = ""
        with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
            print(f"reuse={proof}", file=output)
    else:
        sys.exit("expected prepare, lookup or verify PROOF")
