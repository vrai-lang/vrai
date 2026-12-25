#!/usr/bin/env python3
"""Skip a CI suite when the same inputs already passed it.

A suite's key is a SHA-256 over the suite's name, the runner's OS and architecture, and the
files of the checked-out commit it reads (path, mode, blob hash from `git ls-tree`). With
`--filters gate.yml`, a suite that has a path filter there reads exactly the files its filter
matches: the gate already trusts those lists to skip a suite, ci/filters_check.py checks them,
and the suite's workflow and gate.yml are in every list. A suite without a filter (pipeline,
lean-full) reads every file except the excluded paths. The `fragment` suite is the exception: its
key is the hash ci/fragment_inputs.py defines, and only markers from runs on main count.
A passing run records the key as an Actions artifact named `memo-<suite>-<key>`; a later
run with the same key finds it through the REST API and skips the suite.

Sound up to its declared inputs: a check is skipped only when every file it can read from the
repository is byte-identical to a run that passed. Workflow files are inputs too, so pinned
external refs (elan toolchain, rustup version, checked-out repos) and the steps themselves are
covered. Excluding a path the suite does read, or leaving one out of its gate filter, is the one
way to skip wrongly, so exclusions name only what that suite cannot reach. Tree-sitter scans .spock files even under docs, paper
and research.

Some suites trigger on git pathspecs with exclusions, or compare with a base commit, so the key
above does not describe them. For those, a passing push to main records an artifact named
`passed-<suite>`, and `passed` returns the newest such commit. The workflow skips the suite only
when the suite's inputs are unchanged since that commit, not since the previous push, so a suite
that failed keeps running until it passes. No record means run it.

Only markers recorded by runs whose head is this repository count. A fork's pull request runs
its own copy of the workflows and could upload any artifact name; its markers are ignored.

  memo.py lookup --suite S [--suite T ...] [--exclude P ...] [--filters gate.yml]
      writes `<suite>-key` and `<suite>-hit` (true/false) to $GITHUB_OUTPUT for each suite
      (also `key` and `hit` when there is one suite), and prints where each hit was recorded.
  memo.py key --suite S [--exclude P ...] [--filters gate.yml]
      prints the key.
  memo.py passed --suite S [--suite T ...]
      writes `<suite>-passed` (also `passed` when there is one suite): the newest ancestor of HEAD
      that a run on main recorded as passing the suite, or nothing.

Needs GITHUB_REPOSITORY and a token with actions: read in GH_TOKEN for lookups.
No dependencies beyond Python 3 and git.
"""

import argparse
import fnmatch
import functools
import hashlib
import itertools
import json
import os
import subprocess
import sys
import urllib.parse
import urllib.request

# Root paths only. A path left out of this list only costs a rerun.
DEFAULT_EXCLUDED = ("docs", "paper", "research", "README.md", "REVIEW.md", "NOTICE.md", "LICENSE")


def excluded(path, prefixes):
    return any(path == p or path.startswith(p + "/") for p in prefixes)


def gate_filters(path):
    """{suite: [pattern]} from gate.yml's dorny/paths-filter block (ci/filters_check.py)."""
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from filters_check import parse_filters
    with open(path) as f:
        return parse_filters(f.read())


@functools.lru_cache
def globstar_variants(pattern: str) -> tuple[str, ...]:
    """Each standalone ** can independently match zero directory components.

    fnmatch already crosses slashes for nonempty matches. Keep that conservative
    behavior and also drop the separator when a globstar matches no directories.
    """
    parts = [(part, None) if part == "**" else (part,) for part in pattern.split("/")]
    return tuple("/".join(p for p in variant if p is not None)
                 for variant in itertools.product(*parts))


def matches(path, patterns):
    return any(fnmatch.fnmatchcase(path, variant)
               for pattern in patterns for variant in globstar_variants(pattern))


def tree_entries(suite, prefixes, patterns=None):
    out = subprocess.run(
        ["git", "ls-tree", "-r", "--full-tree", "-z", "HEAD"],
        check=True, capture_output=True,
    ).stdout
    for entry in out.split(b"\0"):
        if not entry:
            continue
        _, path = entry.split(b"\t", 1)
        if patterns is not None:
            if matches(path.decode(), patterns):
                yield entry
            continue
        # acceptance.mjs --root . checks every .spock file in the checkout.
        grammar_input = suite == "tree-sitter" and path.endswith(b".spock")
        if grammar_input or not excluded(path.decode(), prefixes):
            yield entry


def suite_key(suite, extra_excludes, filters=None):
    if suite == "fragment":
        # The one definition of what the fragment build reads; excludes and filters do not apply.
        # Imported here: other suites run memo.py without its siblings.
        import fragment_inputs
        return fragment_inputs.inputs("HEAD")[0]
    patterns = (filters or {}).get(suite)
    prefixes = tuple(p.rstrip("/") for p in DEFAULT_EXCLUDED + tuple(extra_excludes))
    h = hashlib.sha256()
    if patterns is not None:
        # A deletion can otherwise hit an old key that never included the file.
        h.update(b"memo v3 paths\0")
        for p in patterns:
            h.update(b"path " + p.encode() + b"\0")
    else:
        h.update(b"memo v1\0")
    h.update(suite.encode() + b"\0")
    h.update(os.environ.get("RUNNER_OS", "local").encode() + b"\0")
    h.update(os.environ.get("RUNNER_ARCH", "local").encode() + b"\0")
    for p in sorted(prefixes):
        h.update(b"exclude " + p.encode() + b"\0")
    for entry in tree_entries(suite, prefixes, patterns):
        h.update(entry + b"\0")
    return h.hexdigest()


def artifact_name(suite, key):
    return f"memo-{suite}-{key}"


def trusted_markers(name):
    """The unexpired markers with this name from runs of this repository, each with its run."""
    repo = os.environ["GITHUB_REPOSITORY"]
    api = os.environ.get("GITHUB_API_URL", "https://api.github.com")
    url = f"{api}/repos/{repo}/actions/artifacts?per_page=100&name={urllib.parse.quote(name)}"
    req = urllib.request.Request(url, headers={
        "Accept": "application/vnd.github+json",
        "Authorization": f"Bearer {os.environ['GH_TOKEN']}",
        "X-GitHub-Api-Version": "2022-11-28",
    })
    with urllib.request.urlopen(req, timeout=30) as resp:
        artifacts = json.load(resp).get("artifacts", [])
    for a in artifacts:
        run = a.get("workflow_run") or {}
        if a.get("expired") or a.get("name") != name:
            continue
        if not run.get("repository_id") or run.get("head_repository_id") != run["repository_id"]:
            continue  # a fork's run, or one that does not say: untrusted
        yield a, run


def recorded_by(name):
    """The run that recorded a trusted, unexpired marker with this name, or None."""
    for _, run in trusted_markers(name):
        # A lane branch runs its own copy of the workflows: only main may skip the fragment.
        if name.startswith("memo-fragment-") and run.get("head_branch") != "main":
            continue
        return run
    return None


def ancestor_of_head(commit):
    return subprocess.run(["git", "merge-base", "--is-ancestor", commit, "HEAD"],
                          capture_output=True).returncode == 0


def last_passed(suite):
    """The newest ancestor of HEAD that a run on main recorded as passing the suite, or None."""
    markers = sorted(trusted_markers(f"passed-{suite}"),
                     key=lambda m: m[0].get("created_at", ""), reverse=True)
    for _, run in markers:
        sha = run.get("head_sha", "")
        if run.get("head_branch") == "main" and sha and ancestor_of_head(sha):
            return sha
    return None


def passed(suites):
    outputs = []
    for suite in suites:
        try:
            sha = last_passed(suite)
        except Exception as e:  # an API failure only costs a run
            print(f"{suite}: lookup failed ({e}); running it")
            sha = None
        print(f"{suite}: last passed at {sha[:12]}" if sha else f"{suite}: no passing run; running it")
        outputs.append((f"{suite}-passed", sha or ""))
        if len(suites) == 1:
            outputs.append(("passed", sha or ""))
    write_outputs(outputs)


def write_outputs(outputs):
    target = os.environ.get("GITHUB_OUTPUT")
    if target:
        with open(target, "a") as f:
            for k, v in outputs:
                f.write(f"{k}={v}\n")
    else:
        for k, v in outputs:
            print(f"{k}={v}")


def lookup(suites, extra_excludes, filters=None):
    outputs = []
    for suite in suites:
        key = suite_key(suite, extra_excludes, filters)
        try:
            run = recorded_by(artifact_name(suite, key))
        except Exception as e:  # an API failure only costs a run
            print(f"{suite}: lookup failed ({e}); running it")
            run = None
        hit = run is not None
        if hit:
            print(f"{suite}: skipped, these inputs passed in run {run.get('id')} "
                  f"({run.get('head_branch')} {run.get('head_sha', '')[:12]})")
        else:
            print(f"{suite}: no passing run with key {key[:16]}; running it")
        outputs.append((f"{suite}-key", key))
        outputs.append((f"{suite}-hit", "true" if hit else "false"))
        if len(suites) == 1:
            outputs.append(("key", key))
            outputs.append(("hit", "true" if hit else "false"))
            outputs.append(("artifact", artifact_name(suite, key)))
    write_outputs(outputs)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("command", choices=["lookup", "key", "passed"])
    ap.add_argument("--suite", action="append", required=True)
    ap.add_argument("--exclude", action="append", default=[])
    ap.add_argument("--filters", help="gate.yml: key each suite it filters on its filter's paths")
    args = ap.parse_args()
    filters = gate_filters(args.filters) if args.filters else None
    if args.command == "passed":
        passed(args.suite)
    elif args.command == "key":
        for s in args.suite:
            print(suite_key(s, args.exclude, filters))
    else:
        lookup(args.suite, args.exclude, filters)


if __name__ == "__main__":
    sys.exit(main())
