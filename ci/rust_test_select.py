#!/usr/bin/env python3
"""Fail-safe crate-level Rust test selection for spock-rust-tests and local runs.

Given a git diff (base..head) on a pull request, computes the exact transitive
reverse-dependency closure of changed workspace crates using `cargo metadata`
and emits boolean flags for each test group in `.github/workflows/spock.yml`.

Fails open (selects ALL test groups) whenever:
  - the event is not `pull_request` (e.g., `push`, `workflow_dispatch`),
  - git diff or cargo metadata fails or returns no recognized Rust/plugin/README changes,
  - any Cargo.toml, Cargo.lock, toolchain/config, spec/example corpus file,
    justfile, workflow, or unrecognized file changed.
"""
from __future__ import annotations

import argparse
from collections import deque
import json
import os
from pathlib import Path
import re
import subprocess
import sys

CORE_CRATES = ("spock_ir", "spock_types", "spock_engine", "spock_lint", "spock_trace", "spock_migrate")
SHA_RE = re.compile(r"^[0-9a-f]{40}$")
ZERO_SHA = "0" * 40


def workspace_graph(manifest: Path, repo_root: Path) -> tuple[dict[str, str], dict[str, set[str]]]:
    """Return ({rel_dir: pkg_name}, {dep_pkg: {reverse_dependent_pkgs}})."""
    raw = subprocess.check_output(
        ["cargo", "metadata", "--manifest-path", str(manifest), "--no-deps", "--format-version", "1"],
        text=True,
    )
    meta = json.loads(raw)
    dir_to_pkg: dict[str, str] = {}
    workspace_pkgs: set[str] = set()
    for pkg in meta["packages"]:
        name = pkg["name"]
        workspace_pkgs.add(name)
        pkg_dir = Path(pkg["manifest_path"]).resolve().parent
        rel = pkg_dir.relative_to(repo_root.resolve()).as_posix()
        dir_to_pkg[rel] = name

    rev_deps: dict[str, set[str]] = {name: set() for name in workspace_pkgs}
    for pkg in meta["packages"]:
        src = pkg["name"]
        for dep in pkg.get("dependencies", []):
            target = dep["name"]
            if target in workspace_pkgs and dep.get("path"):
                rev_deps[target].add(src)
    return dir_to_pkg, rev_deps


def reverse_closure(seeds: set[str], rev_deps: dict[str, set[str]]) -> set[str]:
    seen = set(seeds)
    q = deque(seeds)
    while q:
        cur = q.popleft()
        for nxt in rev_deps.get(cur, ()):
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    return seen


def all_selected(reason: str) -> dict[str, str]:
    return {
        "all": "true",
        "reason": reason,
        "core_args": " ".join(f"-p {c}" for c in CORE_CRATES),
        "engine_extra": "true",
        "smt": "true",
        "cli": "true",
        "report": "true",
        "spock_bin": "true",
        "wrong_answers": "true",
        "readme": "true",
        "plugins": "true",
        "need_z3": "true",
    }


def select_for_paths(
    changed_files: list[str],
    dir_to_pkg: dict[str, str],
    rev_deps: dict[str, set[str]],
) -> dict[str, str]:
    if not changed_files:
        return all_selected("empty-diff")

    seed_crates: set[str] = set()
    plugins = False
    readme = False
    wrong_answers = False
    matched_any_known = False

    # Match longest crate dir first in case of nesting.
    crate_dirs = sorted(dir_to_pkg.items(), key=lambda kv: len(kv[0]), reverse=True)

    for raw_path in changed_files:
        path = raw_path.strip().lstrip("./")
        if not path:
            continue
        if path in ("README.md",) or path.startswith(("docs/readme/", "tools/readme/")):
            readme = True
            matched_any_known = True
            continue
        if path == "ci/wrong_answers.sh":
            wrong_answers = True
            matched_any_known = True
            continue
        if path.startswith("spock/plugins/"):
            plugins = True
            matched_any_known = True
            continue
        if path.startswith(("docs/", "paper/", "research/")):
            # Cannot affect Rust crates or spock-rust-tests.
            continue
        if path.startswith("spock/crates/spock/tests/fixtures/"):
            # Shared cross-crate fixtures read via include_str!/CARGO_MANIFEST_DIR
            # by spock_smt, spock_trace, and spock_lint (invisible to cargo metadata).
            return all_selected(f"shared-fixture:{path}")

        matched_crate = None
        for rel_dir, pkg in crate_dirs:
            if path.startswith(rel_dir + "/"):
                if path == rel_dir + "/Cargo.toml":
                    return all_selected(f"crate-manifest:{path}")
                matched_crate = pkg
                break
        if matched_crate is not None:
            seed_crates.add(matched_crate)
            matched_any_known = True
            continue

        # Any other file (Cargo.toml, Cargo.lock, rust-toolchain.toml, specs/,
        # examples/, justfile, .github/, ci/, etc.) fails open to all tests.
        return all_selected(f"fail-open:{path}")

    if not matched_any_known:
        return all_selected("no-rust-surface-matched")

    affected = reverse_closure(seed_crates, rev_deps)
    core = [c for c in CORE_CRATES if c in affected]
    engine_extra = "spock_engine" in affected
    smt = "spock_smt" in affected
    cli = "spock-cli" in affected
    report = "spock_report" in affected
    if cli:
        wrong_answers = True
        readme = True
        plugins = True
    if "spock_trace" in affected:
        plugins = True
    spock_bin = cli or wrong_answers or readme or plugins
    need_z3 = smt or cli or wrong_answers or readme

    return {
        "all": "false",
        "reason": f"crates={','.join(sorted(affected)) or 'none'}",
        "core_args": " ".join(f"-p {c}" for c in core),
        "engine_extra": "true" if engine_extra else "false",
        "smt": "true" if smt else "false",
        "cli": "true" if cli else "false",
        "report": "true" if report else "false",
        "spock_bin": "true" if spock_bin else "false",
        "wrong_answers": "true" if wrong_answers else "false",
        "readme": "true" if readme else "false",
        "plugins": "true" if plugins else "false",
        "need_z3": "true" if need_z3 else "false",
    }


def git_changed_files(repo_root: Path, base: str, head: str) -> list[str]:
    merge_base = subprocess.check_output(
        ["git", "-C", str(repo_root), "merge-base", base, head], text=True
    ).strip()
    out = subprocess.check_output(
        ["git", "-C", str(repo_root), "diff", "--name-only", "--no-renames", merge_base, head],
        text=True,
    )
    return [line for line in out.splitlines() if line.strip()]


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--event", default="pull_request")
    ap.add_argument("--base", default="")
    ap.add_argument("--head", default="")
    ap.add_argument("--changed", action="append", default=None)
    ap.add_argument("--manifest", type=Path, default=Path("spock/Cargo.toml"))
    ap.add_argument("--repo-root", type=Path, default=Path("."))
    ap.add_argument("--github-output", type=Path, default=None)
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)

    if args.changed is not None:
        try:
            dir_to_pkg, rev_deps = workspace_graph(args.manifest, args.repo_root)
            result = select_for_paths(args.changed, dir_to_pkg, rev_deps)
        except Exception as exc:
            result = all_selected(f"error:{exc}")
    elif args.event != "pull_request":
        result = all_selected(f"event:{args.event}")
    elif not (SHA_RE.match(args.base) and SHA_RE.match(args.head)) or args.base == ZERO_SHA:
        result = all_selected("missing-sha")
    else:
        try:
            files = git_changed_files(args.repo_root, args.base, args.head)
            dir_to_pkg, rev_deps = workspace_graph(args.manifest, args.repo_root)
            result = select_for_paths(files, dir_to_pkg, rev_deps)
        except Exception as exc:
            result = all_selected(f"error:{exc}")

    if args.github_output is not None:
        with args.github_output.open("a") as f:
            for k, v in result.items():
                f.write(f"{k}={v}\n")
    if args.json or args.github_output is None:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        print(f"rust_test_select: {result['reason']} (all={result['all']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
