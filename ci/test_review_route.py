"""Route changes in throwaway repositories, and watch this one for drift."""

from pathlib import Path
import re
import shlex
import subprocess
import tempfile
import textwrap
import unittest

import review_route

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "ci/review_route.py"
CLAIMED = "docs/research/claimed.md"

# Allow-listed paths that CI already mentions without judging anything by their
# contents. A new mention means the path may now matter to a check: narrow
# review_route.ALLOW, or add it here after confirming that it does not.
MENTIONED = {
    (".github/workflows/f0-proofs.yml", "formal/experimental/f0/frontend/v11_sym"),
    (".github/workflows/f0-smoke.yml", "formal/experimental/f0/**"),
    (".github/workflows/f0-smoke.yml", "formal/experimental/f0/frontend/cli"),
    (".github/workflows/f0-smoke.yml", "formal/experimental/f0/frontend/cli/smoke.py"),
    ("ci/experimental/driver-compat/README.md", "docs/research/spockir-bind-order.md"),
    ("ci/fragment_inputs.py", "formal/experimental/f0/**"),
    ("ci/fragment_inputs.py", "formal/experimental/f0/"),
    ("ci/lowercheck_expected.txt", "docs/F0020-lowering-validation.md"),
    ("ci/test_fragment_inputs.py", "docs/F0029-example.md"),
    ("ci/test_fragment_inputs.py", "docs/research/proof-roadmap.md"),
    ("ci/test_fragment_inputs.py", "docs/F0001-other.md"),
    ("ci/test_fragment_inputs.py", "formal/experimental/f0/frontend/v11/Main.lean"),
    ("ci/test_memo.py", "docs/F0001-design.md"),
    ("ci/test_memo.py", "docs/research/note.md"),
    ("ci/test_memo.py", "formal/experimental/f0/A.lean"),
    ("ci/test_pathspec_filters.py", "formal/experimental/f0/frontend/v11/Main.lean"),
    ("ci/test_rust_test_select.py", "formal/experimental/f0/frontend/v11/Main.lean"),
}


def run(cwd: Path, *args: str) -> str:
    return subprocess.run(args, cwd=cwd, check=True, capture_output=True, text=True).stdout


class Route(unittest.TestCase):
    def setUp(self) -> None:
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.repo = Path(temporary.name)
        run(self.repo, "git", "init", "-q", "-b", "main")
        self.write("docs/review/items.toml", f'[[item]]\nfile = "{CLAIMED}"\n')
        self.write("docs/research/old.md")
        self.write("ci/old.py")
        self.base = self.commit()

    def write(self, path: str, text: str = "unchanged text\n") -> None:
        target = self.repo / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)

    def commit(self, stage: bool = True) -> str:
        if stage:
            run(self.repo, "git", "add", "-A")
        run(self.repo, "git", "-c", "user.name=t", "-c", "user.email=t@example.com",
            "-c", "commit.gpgsign=false", "commit", "-q", "--allow-empty", "-m", "change")
        return run(self.repo, "git", "rev-parse", "HEAD").strip()

    def route(self, base: str, head: str, cwd: Path | None = None) -> list[str]:
        return run(cwd or self.repo, "python3", "-I", "-B", str(SCRIPT),
                   "--git", base, head).splitlines()

    def changed(self, *paths: str) -> list[str]:
        run(self.repo, "git", "checkout", "-q", "--detach", self.base)
        for path in paths:
            self.write(path, "new\n")
        head = self.commit()
        output = self.route(self.base, head)
        self.assertEqual(output[1], f"head {head}")
        return [output[0], *output[2:]]

    def test_allow_list(self) -> None:
        for path in ("formal/experimental/f0/a/B.lean", "docs/F0001-design.md",
                     "docs/designs/x/y.md", "docs/research/note-2.md"):
            with self.subTest(path):
                self.assertEqual(self.changed(path), ["after-merge"])

    def test_everything_else_is_before_merge(self) -> None:
        for path in ("formal/experimental/f0029/A.lean", "docs/research/check_approximation.py",
                     "docs/research/scope-ledger.md", "docs/research/f0029-rust-evidence.schema.json",
                     "research/upstream-parity/exact.spock", "docs/research/sub/note.md",
                     "ci/test_new.py", "REVIEW.md", CLAIMED):
            with self.subTest(path):
                self.assertEqual(self.changed("docs/designs/ok.md", path),
                                 ["before-merge", f"  {path!r}"])

    def test_deletion_and_both_ends_of_a_rename(self) -> None:
        (self.repo / "ci/old.py").unlink()
        self.assertEqual(self.route(self.base, self.commit())[2:], ["  'ci/old.py'"])
        for old, new, forced in (("ci/old.py", "docs/designs/moved.py", "ci/old.py"),
                                 ("docs/research/old.md", "ci/moved.md", "ci/moved.md")):
            with self.subTest(old):
                run(self.repo, "git", "checkout", "-q", "--detach", self.base)
                (self.repo / new).parent.mkdir(parents=True, exist_ok=True)
                run(self.repo, "git", "mv", old, new)
                self.assertEqual(self.route(self.base, self.commit())[2:], [f"  {forced!r}"])

    def test_only_plain_files_are_after_merge(self) -> None:
        link = "docs/designs/link.md"
        sub = "docs/designs/sub"
        for name, path in (("symlink", link), ("submodule", sub),
                           ("executable", "docs/research/old.md")):
            with self.subTest(name):
                run(self.repo, "git", "checkout", "-q", "-f", "--detach", self.base)
                if name == "symlink":
                    (self.repo / link).parent.mkdir(parents=True, exist_ok=True)
                    (self.repo / link).symlink_to("../../REVIEW.md")
                    run(self.repo, "git", "add", link)
                elif name == "submodule":
                    run(self.repo, "git", "update-index", "--add", "--cacheinfo",
                        f"160000,{self.base},{sub}")
                else:
                    run(self.repo, "git", "update-index", "--chmod=+x", path)
                head = self.commit(stage=False)
                self.assertEqual(self.route(self.base, head),
                                 ["before-merge", f"head {head}", f"  {path!r}"])

    def test_odd_names_are_before_merge(self) -> None:
        for path in ("docs/F0001-a\nb.md", "docs/F0001-.md", "docs/designs/a\rb.md",
                     "docs/designs/.gitattributes", "formal/experimental/f0/.gitignore",
                     "formal/experimental/f0/.hidden/A.lean", "formal/experimental/f0/a\tb"):
            with self.subTest(path=path):
                self.assertEqual(self.changed(path), ["before-merge", f"  {path!r}"])

    def test_several_merge_bases_are_before_merge(self) -> None:
        def side(start: str, text: str) -> str:
            run(self.repo, "git", "checkout", "-q", "--detach", start)
            self.write("ci/foo.py", text)
            return self.commit()

        def merge(ours: str, theirs: str) -> str:
            run(self.repo, "git", "checkout", "-q", "--detach", ours)
            run(self.repo, "git", "-c", "user.name=t", "-c", "user.email=t@example.com",
                "-c", "commit.gpgsign=false", "merge", "-q", "-s", "ours", "-m", "merge", theirs)
            return run(self.repo, "git", "rev-parse", "HEAD").strip()

        one, two = side(self.base, "one\n"), side(self.base, "two\n")
        base = merge(two, one)
        merge(one, two)
        self.write("docs/designs/ok.md")
        output = self.route(base, self.commit())
        self.assertEqual(output, ["before-merge", "head unchecked", "error: 2 merge bases"])

    def test_recipe_reads_the_script_from_a_commit(self) -> None:
        recipe = (ROOT / "justfile").read_text().split("\nreview-route base head:\n")[1]
        recipe = textwrap.dedent(recipe.split("\n\n")[0])
        self.write("ci/review_route.py", SCRIPT.read_text())
        base = self.commit()
        self.write("docs/designs/ok.md")
        head = self.commit()
        self.write("ci/review_route.py", "print('from the index')\n")
        run(self.repo, "git", "add", "ci/review_route.py")
        for revision, verdict in ((base, "after-merge"), ("", "before-merge"),
                                  (":0", "before-merge")):
            with self.subTest(base=revision):
                script = recipe.replace("{{quote(base)}}", shlex.quote(revision))
                script = script.replace("{{quote(head)}}", shlex.quote(head))
                self.assertEqual(run(self.repo, "bash", "-c", script).splitlines()[0], verdict)

    def test_diff_starts_at_the_merge_base(self) -> None:
        self.write("docs/designs/ok.md")
        head = self.commit()
        run(self.repo, "git", "checkout", "-q", "--detach", self.base)
        self.write("ci/landed.py")
        self.assertEqual(self.route(self.commit(), head)[0], "after-merge")

    def test_reviewed_items_come_from_the_base(self) -> None:
        self.write(CLAIMED)
        head = self.commit()
        self.write("docs/review/items.toml", "item = []\n")
        self.assertEqual(self.route(self.base, head)[0], "before-merge")

    def test_unreadable_input_is_before_merge(self) -> None:
        self.write("docs/designs/ok.md")
        head = self.commit()
        shallow = self.repo / "shallow"
        run(self.repo, "git", "clone", "-q", "--depth=1", self.repo.as_uri(), str(shallow))
        self.write("docs/review/items.toml", "not toml [")
        broken = self.commit()
        for name, base, to, cwd in (("missing commit", self.base, "0" * 40, None),
                                    ("nothing changed", head, head, None),
                                    ("bad items", broken, head + "", None),
                                    ("shallow", head, head, shallow)):
            with self.subTest(name):
                output = self.route(base, to, cwd)
                self.assertEqual(output[:2], ["before-merge", "head unchecked"])
                if name == "shallow":
                    self.assertEqual(output[2], "error: shallow clone")


class Drift(unittest.TestCase):
    def test_no_new_mention_of_an_allowed_path(self) -> None:
        tracked = run(ROOT, "git", "ls-files", "-z", "--", "REVIEW.md", review_route.ITEMS,
                      "tools/review", ".github", "ci").split("\0")
        token = re.compile(r"(?<![A-Za-z0-9_./-])(?:\./|(?:\.\./)+)?"
                           r"((?:formal/experimental/f0|docs)/[A-Za-z0-9_.*/-]*)")
        found = set()
        for name in filter(None, tracked):
            if name in ("ci/review_route.py", "ci/test_review_route.py"):
                continue
            for match in token.finditer((ROOT / name).read_text(errors="ignore")):
                path = match[1].rstrip(".")
                if path.startswith("formal/experimental/f0/") or review_route.allowed(path):
                    found.add((name, path))
        self.assertEqual(found - MENTIONED, set())


if __name__ == "__main__":
    unittest.main()
