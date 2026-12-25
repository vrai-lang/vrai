#!/usr/bin/env python3
"""Say whether a change is reviewed before or after merge.

Review comes first for what a later fix cannot undo, so every path does unless
ALLOW names it. Anything that cannot be read also gets before-merge.
"""

import os
import re
import subprocess
import sys

ALLOW = tuple(map(re.compile, (
    r"formal/experimental/f0/.+",
    r"docs/F[0-9]{4}-[^/]*\.md",
    r"docs/designs/.+",
    r"docs/research/[a-z0-9][a-z0-9-]*\.md",
)))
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
    merge_base = git("merge-base", base, head).decode().strip()
    # Without rename detection a rename lists both its old and its new path.
    names = git("diff-tree", "-r", "-z", "--name-only", "--no-renames",
                "--ignore-submodules=none", merge_base, head)
    paths = [name.decode() for name in names.split(b"\0") if name]
    if not paths:
        raise ValueError("no changed files")
    return head, [path for path in paths if path in claimed or not allowed(path)]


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
