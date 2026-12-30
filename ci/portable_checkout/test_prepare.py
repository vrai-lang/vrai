"""Exercise real Git checkouts and the unchanged fragment toolchain regression."""
from hashlib import sha256
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

from prepare import prepare

ROOT = Path(__file__).resolve().parents[2]
HERE = Path("ci/portable_checkout")
FRAGMENT = "FragmentBuild.test_wrong_image_toolchain_stops_before_fragment"
FILES = ("ci/test_fragment.py", "ci/fragment.py", "ci/lean_axioms.py",
         ".github/workflows/fragment.yml", "formal/Pipeline/lean-toolchain",
         HERE / "prepare.py", HERE / "justfile")


def git(root: Path, *args: str, data: bytes = b"") -> bytes:
    return subprocess.check_output(["git", "--no-replace-objects", *args], cwd=root,
                                   input=data, stderr=subprocess.PIPE)


def snapshot(root: Path) -> tuple:
    files = {}
    for path in root.rglob("*"):
        name = path.relative_to(root)
        if name.parts[0] == ".git" or path.is_dir():
            continue
        files[name] = (path.lstat().st_mode, os.readlink(path) if path.is_symlink() else path.read_bytes())
    return (files, (root / ".git/index").read_bytes(), (root / ".git/HEAD").read_bytes(),
            git(root, "for-each-ref"), git(root, "count-objects", "-v"))


class Checkout(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()
        self.native = self.base / "source"
        self.archive = self.base / "indexed"
        self.dest = self.base / "private space"
        self.native.mkdir()
        for name in FILES:
            path = self.native / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, path)
        (self.native / ".gitignore").write_text("ignored\n")
        (self.native / "tool").write_bytes(b"original\n")
        (self.native / "tool").chmod(0o755)
        (self.native / "ci/link").symlink_to("../tool")
        git(self.native, "init", "-q", "--template=")
        self.commit("parent", empty=True)
        git(self.native, "add", "-A")
        self.commit("fixture private message")
        self.revision = git(self.native, "rev-parse", "HEAD").decode().strip()
        self.tree = git(self.native, "rev-parse", "HEAD^{tree}")
        self.raw = git(self.native, "cat-file", "commit", "HEAD")
        shutil.copytree(self.native, self.archive, symlinks=True, ignore=shutil.ignore_patterns(".git"))
        git(self.archive, "init", "-q", "--template=")
        git(self.archive, "add", "-A")

    def commit(self, message: str, *, empty: bool = False):
        git(self.native, "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
            "commit", "-qm", message, *(["--allow-empty"] if empty else []))

    def invoke(self, root: Path, revision=None, encoded=None, **env):
        result = subprocess.run(
            [sys.executable, "-B", *(["-OO"] if sys.flags.optimize else []),
             str(HERE / "prepare.py"), self.revision if revision is None else revision, str(self.dest)],
            cwd=root, env={**os.environ, **env}, capture_output=True,
            input=self.raw.hex().encode() if encoded is None else encoded)
        output = result.stdout + result.stderr
        self.assertFalse(b"fixture private message" in output or self.raw.hex().encode() in output)
        return result

    def refuse(self, root=None, **kwargs):
        root = root or self.archive
        before = snapshot(root)
        result = self.invoke(root, **kwargs)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(b"portable checkout refused:", result.stderr)
        self.assertEqual(result.stdout, b"")
        self.assertEqual(snapshot(root), before)
        self.assertFalse(self.dest.exists())

    def fragment(self, root: Path, *, unborn=False):
        self.assertEqual((root / "ci/test_fragment.py").read_bytes(), (ROOT / "ci/test_fragment.py").read_bytes())
        result = subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-s", "ci",
                                 "-p", "test_fragment.py", "-k", FRAGMENT, "-v"],
                                cwd=root, text=True, capture_output=True)
        self.assertIn("Ran 1 test", result.stderr)
        if unborn:
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertIn("['git', 'rev-parse', 'HEAD']", result.stderr)
            self.assertIn("exit status 128", result.stderr)
        else:
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertIn("... ok", result.stderr)

    def check_result(self, root: Path):
        self.assertEqual(git(root, "rev-parse", "HEAD").decode().strip(), self.revision)
        self.assertEqual(git(root, "rev-parse", "HEAD^{tree}"), self.tree)
        self.assertEqual(git(root, "write-tree"), self.tree)
        self.assertTrue((root / "tool").stat().st_mode & stat.S_IXUSR)
        self.assertEqual(os.readlink(root / "ci/link"), "../tool")
        self.assertEqual(git(root, "status", "--porcelain"), b"")
        self.fragment(root)
        self.assertEqual(git(root, "status", "--porcelain"), b"")

    def test_unborn_fragment_fails_then_both_toolchain_branches_pass_detached(self):
        before = snapshot(self.archive)
        self.fragment(self.archive, unborn=True)
        result = self.invoke(self.archive)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, os.fsencode(self.dest) + b"\n")
        self.assertEqual(stat.S_IMODE(self.dest.stat().st_mode), 0o700)
        self.assertEqual((self.dest / ".git/HEAD").read_text().strip(), self.revision)
        self.check_result(self.dest)
        self.assertEqual(snapshot(self.archive), before)

    def test_native_just_recipe_returns_source_without_writes(self):
        before = snapshot(self.native)
        result = subprocess.run(["just", "-f", str(HERE / "justfile"), "prepare",
                                 self.revision, str(self.dest)], cwd=self.native, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, os.fsencode(self.native) + b"\n")
        self.assertFalse(self.dest.exists())
        self.assertEqual(snapshot(self.native), before)
        self.check_result(self.native)

    def test_archive_recipe_transports_only_the_bound_object_quietly(self):
        before = snapshot(self.archive)
        result = subprocess.run(["just", "-f", str(HERE / "justfile"), "prepare", self.revision,
                                 str(self.dest), self.raw.hex()], cwd=self.archive, capture_output=True)
        self.assertEqual(result.returncode, 0)
        self.assertFalse(result.stderr)
        self.assertTrue(result.stdout == os.fsencode(self.dest) + b"\n")
        self.assertEqual(git(self.dest, "rev-parse", "HEAD").decode().strip(), self.revision)
        self.assertEqual(snapshot(self.archive), before)

    def test_wrong_revision_and_missing_or_malformed_input(self):
        for revision in ("", "HEAD", "0" * 40, "1" * 40, self.revision[:12]):
            with self.subTest(revision=revision):
                self.refuse(revision=revision, GITHUB_SHA=self.revision, SOURCE=self.revision)
        for encoded in (b"", b"zz", b"123", b"00"):
            with self.subTest(length=len(encoded)):
                self.refuse(encoded=encoded)

    def test_malformed_commit_even_with_matching_hash_and_tree(self):
        raw = b"tree " + self.tree + b"\nfixture private message\n"
        oid = git(self.native, "hash-object", "--literally", "-t", "commit", "--stdin", data=raw)
        self.refuse(revision=oid.decode().strip(), encoded=raw.hex().encode())

    def test_changed_index_even_when_worktree_matches_it(self):
        for root in (self.archive, self.native):
            (root / "tool").write_text("changed\n")
            git(root, "add", "tool")
            self.refuse(root)

    def test_dirty_tracked_input_even_if_hidden_from_status(self):
        for root in (self.archive, self.native):
            git(root, "update-index", "--assume-unchanged", "tool")
            (root / "tool").write_text("modified\n")
            self.refuse(root)

    def test_file_mode_and_symlink_changes(self):
        (self.archive / "tool").chmod(0o644)
        self.refuse()
        (self.archive / "tool").chmod(0o755)
        link = self.archive / "ci/link"
        link.unlink()
        link.symlink_to(self.native / "tool")
        self.refuse()

    def test_extra_inputs_including_ignored(self):
        for root in (self.archive, self.native):
            for name in ("extra", "ignored"):
                (root / name).touch()
                self.refuse(root)
                (root / name).unlink()

    def test_occupied_or_in_tree_destination(self):
        self.dest.mkdir()
        (self.dest / "keep").write_bytes(b"keep")
        for root in (self.native, self.archive):
            self.assertNotEqual(self.invoke(root).returncode, 0)
            self.assertEqual((self.dest / "keep").read_bytes(), b"keep")
        self.dest = self.archive / "output"
        self.refuse()

    def test_existing_different_head_even_with_identical_tree(self):
        self.commit("different revision", empty=True)
        self.assertEqual(git(self.native, "rev-parse", "HEAD^{tree}"), self.tree)
        self.refuse(self.native)

    def test_replacement_refs_and_nonempty_archive_refs(self):
        git(self.native, "replace", "HEAD", "HEAD^")
        self.refuse(self.native)
        git(self.archive, "update-ref", "refs/tags/other", git(self.archive, "write-tree").decode().strip())
        self.refuse()

    def test_git_overrides_cannot_redirect_validation_or_writes(self):
        before = snapshot(self.native)
        (self.archive / "tool").write_text("modified\n")
        self.refuse(GIT_DIR=str(self.native / ".git"), GIT_WORK_TREE=str(self.native),
                    GIT_INDEX_FILE=str(self.native / ".git/index"), GIT_TRACE="1",
                    GIT_OBJECT_DIRECTORY=str(self.native / ".git/objects"))
        self.assertEqual(snapshot(self.native), before)

    def test_missing_index_blob_does_not_fall_back_to_worktree(self):
        blob = git(self.archive, "rev-parse", ":tool").decode().strip()
        (self.archive / ".git/objects" / blob[:2] / blob[2:]).unlink()
        self.refuse()


def check_runner(revision: str, tree: str, encoded: bytes) -> None:
    with TemporaryDirectory() as tmp:
        root = prepare(ROOT, Path(tmp).resolve() / "src", revision, encoded)
        if (git(root, "rev-parse", "HEAD^{tree}").decode().strip() != tree
                or git(root, "status", "--porcelain")):
            sys.exit("unexpected runner tree or status")
        print(f"verified {revision} tree={tree} native={root == ROOT} optimize={sys.flags.optimize}", flush=True)
        for path in (HERE / "justfile", HERE / "prepare.py", HERE / "test_prepare.py", *FILES[:5]):
            print(sha256((root / path).read_bytes()).hexdigest(), path, flush=True)


if __name__ == "__main__":
    if len(sys.argv) == 3:
        check_runner(sys.argv[1], sys.argv[2], sys.stdin.buffer.read())
        del sys.argv[1:]
    unittest.main(verbosity=2)
