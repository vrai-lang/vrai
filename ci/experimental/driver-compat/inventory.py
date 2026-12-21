"""List the four Git entries for every divergent path, without rename inference."""
from collections import Counter
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
MAIN = "2db55beb7f1e3b4873df438868530ed7231869fb"
B0 = "cd26ecc945029b9f5f5d86f511768581bd6c6051"
ORDER = "837f399fab25d62a0f03d0e942826e2db0af8589"
CHUNKS = "21efaed4d31531ecdc3bd4624d6f9e9f5319d3d8"
SCALE = "c7180b38c0305a56b6d60c6557a46414d7161efd"


def git(*args: str) -> str:
    return subprocess.check_output(["git", *args], text=True, cwd=ROOT)


def tree(commit: str) -> dict[str, str]:
    result = {}
    for entry in git("ls-tree", "-rz", commit).split("\0"):
        if entry:
            meta, path = entry.split("\t", 1)
            mode, _, oid = meta.split()
            result[path] = f"{mode}:{oid}"
    return result


def main() -> None:
    if set(git("merge-base", "--all", MAIN, B0).split()) != {ORDER, CHUNKS}:
        raise SystemExit("need both merge bases and full history")
    refs = (ORDER, CHUNKS, MAIN, B0)
    trees = {r: tree(r) for r in refs}
    for left, right in ((ORDER, MAIN), (ORDER, B0), (CHUNKS, MAIN), (CHUNKS, B0), (MAIN, B0)):
        a, b = trees[left], trees[right]
        changed = {p for p in a.keys() | b.keys() if a.get(p) != b.get(p)}
        if changed != set(git("diff", "--no-renames", "--name-only", left, right).splitlines()):
            raise SystemExit(f"tree and diff disagree for {left}..{right}")
        counts = Counter("A" if p not in a else "D" if p not in b else "M" for p in changed)
        print(left[:9], right[:9], dict(sorted(counts.items())), file=sys.stderr)

    print("path", *(r[:9] for r in refs), sep="\t")
    for path in sorted(trees[MAIN].keys() | trees[B0].keys()):
        if trees[MAIN].get(path) != trees[B0].get(path):
            print(path, *(trees[r].get(path, "-") for r in refs), sep="\t")

    scale = tree(SCALE)
    for prefix in ("ci/experimental/scale/", "formal/experimental/scale/"):
        paths = {p for p in scale if p.startswith(prefix)}
        if not paths or paths.intersection(trees[MAIN]) or paths.intersection(trees[B0]):
            raise SystemExit(f"recheck scale overlay at {prefix}")
        print(f"{len(paths)} paths only in scale overlay under {prefix}", file=sys.stderr)


if __name__ == "__main__":
    main()
