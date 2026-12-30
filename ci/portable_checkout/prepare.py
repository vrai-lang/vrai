"""Return this exact checkout, or restore a ref-free indexed export in private scratch.

Supply an independent full revision and a fresh absolute destination outside the
repository. For an export, pipe the hex of the original git --no-replace-objects
cat-file commit REVISION on stdin. Only the checkout path goes to stdout.
"""
from hashlib import sha1
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys


def require(condition: object, message: str) -> None:
    if not condition:
        raise ValueError(message)


def git(root: Path, *args: str, data: bytes = b"", **paths: str) -> bytes:
    # No inherited config, repository selection, tracing, replacement objects
    # or lazy fetch. Never include Git diagnostics or object bytes in errors.
    env = dict(PATH=os.environ["PATH"], GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
               GIT_ALLOW_PROTOCOL="", GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0", **paths)
    result = subprocess.run(
        ["git", "--no-replace-objects", "-c", "core.fsmonitor=false",
         "-c", f"core.hooksPath={os.devnull}", *args],
        cwd=root, env=env, input=data, capture_output=True)
    require(result.returncode == 0, f"git {args[0]} failed")
    return result.stdout


def check_files(root: Path) -> bytes:
    # Include even ignored files. Compare raw contents and modes, independent of
    # Git's stat cache, assume-unchanged, skip-worktree, filters and core.fileMode.
    require(not git(root, "ls-files", "-z", "--others"), "extra checkout inputs")
    index = git(root, "ls-files", "-z", "--stage")
    require(index, "missing or empty index")
    for entry in index.rstrip(b"\0").split(b"\0"):
        info, name = entry.split(b"\t", 1)
        mode, oid, stage = info.split()
        relative = Path(os.fsdecode(name))
        path = root / relative
        require(stage == b"0" and not relative.is_absolute() and ".." not in relative.parts
                and ".git" not in relative.parts and path.parent.resolve(strict=True) == path.parent,
                "unsafe index entry")
        bits = path.lstat().st_mode
        if stat.S_ISLNK(bits):
            target = os.readlink(path)
            require(not os.path.isabs(target), "absolute symlink")
            resolved = path.resolve(strict=True)
            require(resolved.is_relative_to(root) and ".git" not in resolved.relative_to(root).parts,
                    "unsafe symlink")
            actual, content = b"120000", os.fsencode(target)
        else:
            require(stat.S_ISREG(bits), "unsupported file type")
            actual = b"100755" if bits & stat.S_IXUSR else b"100644"
            content = path.read_bytes()
        blob = sha1(f"blob {len(content)}\0".encode() + content).hexdigest().encode()
        require((mode, oid) == (actual, blob), "dirty tracked input")
    return index


def check_head(root: Path, revision: str, tree: bytes) -> None:
    require(git(root, "rev-parse", "--verify", "HEAD") == revision.encode() + b"\n",
            "wrong checkout revision")
    require(git(root, "rev-parse", "--verify", "HEAD^{tree}") == tree, "wrong checkout tree")
    git(root, "diff-index", "--cached", "--quiet", "--no-ext-diff", "HEAD", "--")


def prepare(root: Path, destination: Path, revision: str, commit_hex: bytes) -> Path:
    require(re.fullmatch("[0-9a-f]{40}", revision) and revision != "0" * 40,
            "expected a full revision")
    root = root.resolve(strict=True)
    require(git(root, "rev-parse", "--show-toplevel") == os.fsencode(root) + b"\n",
            "expected a repository root")
    common = git(root, "rev-parse", "--path-format=absolute", "--git-common-dir")
    require(destination.is_absolute() and not os.path.lexists(destination), "expected fresh destination")
    destination = destination.parent.resolve(strict=True) / destination.name
    require(not destination.is_relative_to(root)
            and not destination.is_relative_to(os.fsdecode(common.rstrip(b"\n"))),
            "destination inside repository")

    # A failed HEAD lookup alone is not evidence of an unborn branch.
    head = git(root, "rev-parse", "--revs-only", "HEAD")
    if head:
        require(head == revision.encode() + b"\n", "wrong checkout revision")
        require(not git(root, "for-each-ref", "refs/replace/"), "replacement refs present")
        original = git(root, "cat-file", "commit", revision)
        if commit_hex:
            require(original.hex().encode() == commit_hex, "wrong commit input")
        raw = original
    else:
        require(git(root, "symbolic-ref", "HEAD").startswith(b"refs/heads/")
                and not git(root, "for-each-ref"), "expected a ref-free unborn checkout")
        require(re.fullmatch(rb"(?:[0-9a-f]{2})+", commit_hex), "missing or invalid commit input")
        raw = bytes.fromhex(commit_hex.decode())

    require(git(root, "hash-object", "-t", "commit", "--stdin", data=raw) == revision.encode() + b"\n",
            "wrong commit revision")
    # hash-object alone accepts commits without author or committer headers.
    header = re.match(rb"tree ([0-9a-f]{40}\n)(?:parent [0-9a-f]{40}\n)*"
                      rb"author [^\n]+\ncommitter [^\n]+\n", raw)
    if not header or b"\n\n" not in raw:
        raise ValueError("malformed commit")
    tree = header[1]
    index = check_files(root)
    if head:
        check_head(root, revision, tree)
        return root

    destination.mkdir(mode=0o700)
    try:
        git(destination, "init", "--quiet", "--template=")
        # Only this read uses the export's index and objects. Use the fresh
        # repository's config so the source cannot select a checkout filter.
        def source_path(name: str) -> str:
            path = git(root, "rev-parse", "--path-format=absolute", "--git-path", name)
            return os.fsdecode(path.removesuffix(b"\n"))

        git(destination, "checkout-index", "--all", GIT_INDEX_FILE=source_path("index"),
            GIT_OBJECT_DIRECTORY=source_path("objects"))
        git(destination, "add", "--force", "--all")
        require(git(destination, "write-tree") == tree, "index differs from commit tree")
        require(check_files(destination) == index, "restored index differs from source")
        restored = git(destination, "hash-object", "-t", "commit", "-w", "--stdin", data=raw)
        require(restored == revision.encode() + b"\n", "wrong restored revision")
        # Only this commit is available. Check its structure without requiring history.
        (destination / ".git/shallow").write_bytes(restored)
        git(destination, "fsck", "--strict", "--no-progress", revision)
        git(destination, "update-ref", "--no-deref", "HEAD", revision)
        check_head(destination, revision, tree)
        return destination
    except BaseException:
        shutil.rmtree(destination)
        raise


if __name__ == "__main__":
    try:
        sha, target = sys.argv[1:]
        print(prepare(Path(__file__).resolve().parents[2], Path(target), sha, sys.stdin.buffer.read()))
    except (OSError, RuntimeError, ValueError) as error:
        sys.exit(f"portable checkout refused: {error}")
