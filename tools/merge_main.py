"""Merge origin/main, regenerating the unsigned v1.1 fingerprints from the staged sources."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

F0 = Path("formal/experimental/f0")
FRONTEND = F0 / "frontend"
INDEX = FRONTEND / "review_v11/index.json"
STATEMENTS = FRONTEND / "statement_v11"


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", *args])


def changed(*options: str) -> set[Path]:
    names = git("diff", "--no-ext-diff", "--name-only", "-z", *options)
    return {Path(os.fsdecode(name)) for name in names.split(b"\0") if name}


def start(head: Path, marker: Path) -> None:
    branch = git("branch", "--show-current").decode().strip()
    if not branch or branch == "main":
        sys.exit("Switch to a topic branch first.")
    if git("status", "--porcelain", "--untracked-files=no"):
        sys.exit("Commit or stash tracked changes before merging.")
    git("fetch", "origin", "refs/heads/main:refs/remotes/origin/main")
    target = git("rev-parse", "refs/remotes/origin/main")
    result = subprocess.run(["git", "merge", "--no-ff", "--no-commit", "--no-autostash", "--no-rerere-autoupdate",
                             "-m", f"Merge origin/main into {branch}", target.decode().strip()])
    if not head.exists():
        sys.exit(result.returncode)  # Already up to date, or Git refused the merge.
    if result.returncode not in (0, 1) or head.read_bytes() != target:
        sys.exit("Unexpected merge state. Inspect git status.")
    # Another worktree may fetch a newer main while the user resolves conflicts.
    marker.write_bytes(git("rev-parse", "HEAD") + target)


def tracks_index() -> bool:
    # Stage zero is the merged file. In an unresolved conflict, honor a deletion
    # on either side and only regenerate when both parents still carry the file.
    entries = git("ls-files", "--stage", "--", str(INDEX)).splitlines()
    stages = {int(entry.split()[2]) for entry in entries}
    return 0 in stages or {2, 3} <= stages


def regenerate(tree: Path, build: Path, with_index: bool) -> set[Path]:
    # A merge driver sees the pre-merge working tree. Export stage zero instead.
    # Unmerged paths are absent. Remove cleanly merged copies too, so only files
    # actually written by the merged generators can be staged.
    git("checkout-index", "--all", f"--prefix={tree}/")
    for path in [tree / INDEX, *(tree / STATEMENTS).glob("p1*.json")]:
        path.unlink(missing_ok=True)

    def run(script: Path, *args: str) -> None:
        subprocess.run([sys.executable, "-B", script, *args], cwd=tree, check=True)

    layer = "cli" if with_index else "v11"
    run(F0 / "cache_build.py", "build", "--layer", layer, "--out", str(build), "--quiet")
    run(FRONTEND / "v11/p1.py", str(build), "--write")
    outputs = {p.relative_to(tree) for p in (tree / STATEMENTS).glob("p1*.json")}
    if with_index:
        run(FRONTEND / "review_v11/index.py", str(build), "--write")
        outputs.add(INDEX)
    return outputs


def main() -> None:
    head = Path(os.fsdecode(git("rev-parse", "--git-path", "MERGE_HEAD").strip()))
    marker = head.with_name("vrai-merge-main")
    if not head.exists():
        start(head, marker)
    parents = git("rev-parse", "HEAD") + head.read_bytes()
    if not marker.exists() or marker.read_bytes() != parents:
        sys.exit("A different merge is in progress. Inspect git status.")

    conflicts = changed("--diff-filter=U")
    sources = {p for p in conflicts if p != INDEX and not (p.parent == STATEMENTS and p.match("p1*.json"))}
    if sources:
        sys.exit("Resolve and stage these files, then rerun just merge-main:\n" +
                 "\n".join(map(str, sorted(sources))))
    if changed() - conflicts:
        sys.exit("Stage your source resolutions before rerunning just merge-main.")

    print("Regenerating v1.1 fingerprints from staged sources...", flush=True)
    before = git("ls-files", "--stage", "-z")
    started = time.monotonic()
    with tempfile.TemporaryDirectory(prefix="merge-main-") as tmp:
        tree = Path(tmp) / "tree"
        outputs = regenerate(tree, Path(tmp) / "build", tracks_index())
        if missing := conflicts - outputs - {INDEX}:
            sys.exit(f"Generator did not produce {sorted(missing)}. Resolve manually.")
        paths = [str(p) for p in sorted(outputs)]
        git("ls-files", "--error-unmatch", "--", *paths)
        if (not head.exists() or parents != git("rev-parse", "HEAD") + head.read_bytes()
                or git("ls-files", "--stage", "-z") != before or changed() - conflicts):
            sys.exit("Merge changed during regeneration. Inspect git status and rerun just merge-main.")
        for path in outputs:
            if path.is_symlink() or not path.is_file():
                sys.exit(f"Expected a regular tracked file at {path}.")
        for path in outputs:
            path.write_bytes((tree / path).read_bytes())
        if INDEX in conflicts and INDEX not in outputs:
            git("rm", "--", str(INDEX))
        git("add", "--", *paths)
    print(f"Regenerated {len(outputs)} files in {time.monotonic() - started:.1f}s", flush=True)
    subprocess.run(["git", "commit", "--no-edit"], check=True)
    marker.unlink()


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError) as error:
        sys.exit(f"{error}. Inspect git status before retrying.")
