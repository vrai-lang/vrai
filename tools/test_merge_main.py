"""End-to-end replays of two Dec 26 merges. Only the remote is local."""
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

COMMAND = Path(__file__).with_name("merge_main.py").resolve()
GENERATED = "af322bd8822115cd72886e812e65f7ab108b5543"
MIXED = "6faccf41d59a1c7a1f1d8c2f7ef701199962abee"
F0 = Path("formal/experimental/f0")
FRONTEND = F0 / "frontend"
INDEX = FRONTEND / "review_v11/index.json"


class MergeMain(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.repo = Path(tmp.name) / "repo"
        subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", ".", self.repo], check=True)
        self.git("remote", "set-url", "origin", ".")
        self.git("config", "user.name", "Merge Test")
        self.git("config", "user.email", "merge@example.invalid")
        self.git("config", "commit.gpgsign", "false")
        self.git("config", "rerere.enabled", "false")

    def git(self, *args: str) -> str:
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def checkout(self, merge: str) -> None:
        self.git("switch", "-qc", "topic", f"{merge}^1")
        self.git("branch", "-f", "main", f"{merge}^2")

    def merge(self, error: str = "") -> None:
        result = subprocess.run([sys.executable, "-B", COMMAND], cwd=self.repo, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if error:
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn(error, result.stdout)
        else:
            self.assertEqual(result.returncode, 0, result.stdout)
            for line in result.stdout.splitlines():
                if line.startswith("Regenerated"):
                    print(line, flush=True)

    def test_generated_only_matches_fresh_build(self) -> None:
        self.checkout(GENERATED)
        plain = subprocess.run(["git", "merge", "--no-commit", "main"], cwd=self.repo, capture_output=True)
        self.assertEqual(plain.returncode, 1, plain.stderr)
        conflicts = self.git("diff", "--name-only", "--diff-filter=U").splitlines()
        self.assertEqual(len(conflicts), 16)
        self.assertIn(str(INDEX), conflicts)
        self.git("merge", "--abort")

        self.merge()
        self.assertEqual(self.git("show", "-s", "--format=%P"), self.git("show", "-s", "--format=%P", GENERATED))
        self.assertEqual(self.git("diff", "--name-only", GENERATED, "HEAD", "--", *conflicts), "")
        # Recompile from this merge without the shared cache and rewrite both levels of JSON.
        build = self.repo.parent / "cold"
        f0 = self.repo / F0
        subprocess.run(["just", "cache-build", build, "cli", "4", "--no-cache"], cwd=f0, check=True)
        subprocess.run(["just", "p1", build, "--write"], cwd=f0 / "frontend/v11", check=True)
        subprocess.run(["just", "index", build, "--write"], cwd=f0 / "frontend/review_v11", check=True)
        self.assertEqual(self.git("status", "--porcelain"), "")

    def replay_without_index(self, *, legacy_topic: bool) -> None:
        self.checkout(GENERATED)
        self.git("switch", "-q", "main")
        self.git("rm", str(INDEX))
        self.git("commit", "-qm", "Stop tracking the review index")
        self.git("switch", "-q", "topic")
        if not legacy_topic:
            self.git("rm", str(INDEX))
            self.git("commit", "-qm", "Stop tracking the review index")
            (self.repo / INDEX).write_text("local output")

        self.merge()
        self.assertEqual(self.git("ls-files", "--", str(INDEX)), "")
        self.assertEqual(self.git("diff", "--name-only", GENERATED, "HEAD", "--",
                                  str(FRONTEND / "statement_v11")), "")

    def test_manifest_conflicts_leave_untracked_index_alone(self) -> None:
        self.replay_without_index(legacy_topic=False)
        self.assertEqual((self.repo / INDEX).read_text(), "local output")

    def test_manifest_conflicts_keep_index_deletion_from_main(self) -> None:
        self.replay_without_index(legacy_topic=True)
        self.assertEqual(self.git("status", "--porcelain"), "")

    def test_waits_for_source_and_recovers_from_generator_failure(self) -> None:
        self.checkout(MIXED)
        source = str(FRONTEND / "v11/justfile")
        self.merge("Resolve and stage")
        self.assertEqual(self.git("rev-parse", "HEAD"), self.git("rev-parse", MIXED + "^1"))
        self.assertIn(source, self.git("diff", "--name-only", "--diff-filter=U").splitlines())
        original = (self.repo / INDEX).read_bytes()
        # A fetch in another worktree advances origin/main while we resolve the source.
        self.git("update-ref", "refs/remotes/origin/main", MIXED)
        self.git("restore", "--source", MIXED, "--staged", "--worktree", "--", source)
        control = str(FRONTEND / "v11/controls.py")
        # Leave the control on disk. The generator must see only the staged tree.
        self.git("rm", "--cached", control)
        self.merge("no controls at v11/controls.py")
        self.assertEqual((self.repo / INDEX).read_bytes(), original)
        self.assertIn(str(INDEX), self.git("diff", "--name-only", "--diff-filter=U").splitlines())
        self.git("restore", "--source", MIXED, "--staged", "--worktree", "--", control)
        self.merge()
        self.assertEqual(self.git("rev-parse", "HEAD^2"), self.git("rev-parse", MIXED + "^2"))
        self.assertEqual(self.git("rev-parse", "HEAD^{tree}"), self.git("rev-parse", MIXED + "^{tree}"))
        self.assertEqual(self.git("status", "--porcelain"), "")

    def test_leaves_local_work_and_unrelated_merges_alone(self) -> None:
        self.checkout(GENERATED)
        (self.repo / "AGENTS.md").write_text("local work")
        self.git("add", "AGENTS.md")
        self.merge("Commit or stash")
        self.assertEqual(self.git("show", ":AGENTS.md"), "local work")
        self.git("restore", "--source", "HEAD", "--staged", "--worktree", "AGENTS.md")
        subprocess.run(["git", "merge", "--no-commit", "main"], cwd=self.repo, capture_output=True)
        before = self.git("ls-files", "--unmerged")
        self.assertTrue(before)
        self.merge("different merge")
        self.assertEqual(self.git("ls-files", "--unmerged"), before)


if __name__ == "__main__":
    unittest.main()
