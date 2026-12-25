#!/usr/bin/env python3
"""Say whether a change is reviewed before or after merge.

Review comes first for what a later fix cannot undo, so every path does unless
ALLOW names it. Anything that cannot be read also gets before-merge.
"""

import os
import re
import subprocess
import sys

# A plain name: no control characters, and no dotfile such as .gitattributes.
NAME = r"[A-Za-z0-9_][A-Za-z0-9._-]*"
ALLOW = tuple(map(re.compile, (
    rf"formal/experimental/f0/(?:{NAME}/)*{NAME}",
    rf"docs/F[0-9]{{4}}-{NAME}\.md",
    rf"docs/designs/(?:{NAME}/)*{NAME}",
    r"docs/research/[a-z0-9][a-z0-9-]*\.md",
)))
# Absent, or a regular file: a symlink, submodule or executable is not.
PLAIN = frozenset({b"000000", b"100644"})
DENY = frozenset({"docs/research/scope-ledger.md"})
ITEMS = "docs/review/items.toml"


def allowed(path: str) -> bool:
    return path not in DENY and any(p.fullmatch(path) for p in ALLOW)


def git(*args: str) -> bytes:
    env = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1")
    return subprocess.run(["git", *args], check=True, capture_output=True, env=env).stdout


def commit(revision: str) -> str:
    return git("rev-parse", "--verify", "--end-of-options", revision + "^{commit}").decode().strip()


def route(base: str, head: str) -> tuple[str, list[str]]:
    """Return the resolved head and the paths that force before-merge."""
    import tomllib  # here, so a Python without it still answers before-merge

    if git("rev-parse", "--is-shallow-repository").strip() != b"false":
        raise ValueError("shallow clone")
    base, head = commit(base), commit(head)
    reviewed = tomllib.loads(git("show", f"{base}:{ITEMS}").decode())
    claimed = {item["file"] for item in reviewed["item"]}
    merge_bases = git("merge-base", "--all", base, head).decode().split()
    if len(merge_bases) != 1:
        raise ValueError(f"{len(merge_bases)} merge bases")
    # Without rename detection a rename lists both its old and its new path.
    fields = git("diff-tree", "-r", "-z", "--raw", "--no-renames",
                 "--ignore-submodules=none", merge_bases[0], head).split(b"\0")[:-1]
    if not fields:
        raise ValueError("no changed files")
    forced = []
    # Each change is ":<old mode> <new mode> <old id> <new id> <status>", then its path.
    for change, name in zip(fields[::2], fields[1::2], strict=True):
        path = name.decode()
        modes = set(change.lstrip(b":").split()[:2])
        if not modes <= PLAIN or path in claimed or not allowed(path):
            forced.append(path)
    return head, forced


def main(argv: list[str]) -> int:
    if len(argv) != 3 or argv[0] != "--git":
        print("usage: review_route.py --git <base> <head>", file=sys.stderr)
        return 2
    try:
        head, forced = route(argv[1], argv[2])
    except Exception as error:
        detail = getattr(error, "stderr", b"") or str(error).encode()
        print(f"before-merge\nhead unchecked\nerror: {detail.decode(errors='replace').strip()}")
        return 0
    print("before-merge" if forced else "after-merge")
    print(f"head {head}")
    for path in forced:
        print(f"  {path!r}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
