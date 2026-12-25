"""Exercise the workflows' actual memo arguments against small, real Git trees."""
import io
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import sys
import tempfile
import textwrap
import unittest
from unittest.mock import patch

import fragment_inputs
import memo


def keys(repo, workflow):
    # Accept either a single line or a folded scalar with --exclude continuations.
    text = Path(f".github/workflows/{workflow}.yml").read_text()
    commands = re.findall(r"python3 ci/memo\.py lookup ([^\n]+(?:\n +--[^\n]+)*)", text)
    # gate.yml also looks the fragment up, keyed by ci/fragment_inputs.py rather than a filter.
    command, = [c for c in commands if c != "--suite fragment"]
    args = shlex.split(command)
    # --filters names gate.yml in this checkout; the fixture repository has none.
    args = [str(Path(a).resolve()) if i and args[i - 1] == "--filters" else a for i, a in enumerate(args)]
    suites = [args[i + 1] for i, arg in enumerate(args) if arg == "--suite"]
    output = subprocess.check_output(
        [sys.executable, Path("ci/memo.py").resolve(), "key", *args], cwd=repo, text=True)
    return dict(zip(suites, output.splitlines()))


def git(repo, *args):
    subprocess.run(["git", "-c", "user.name=Fixture", "-c", "user.email=ci@example.org",
                    "-c", "commit.gpgsign=false", *args], cwd=repo, check=True)


def binary_key(repo):
    # Run the composite action's key step with local equivalents of Actions inputs.
    action = Path(".github/actions/spock-bins/action.yml").read_text()
    block, = re.findall(r"    - id: key\n      shell: bash\n      run: \|\n((?:        .*\n)+)", action)
    script = textwrap.dedent(block).replace("${{ runner.arch }}", "X64")
    output = repo / "output"
    output.write_text("")
    subprocess.run(["bash", "-eo", "pipefail", "-c", script], cwd=repo, check=True,
                   env={**os.environ, "GITHUB_OUTPUT": str(output)})
    return output.read_text().strip()


class MemoTest(unittest.TestCase):
    def test_root_configuration_invalidates_spock_caches(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)

            git(repo, "init", "-q")
            for path in ("spock/Cargo.toml", "tools/spock/ir_dump.rs", ".github/actions/spock-bins/action.yml"):
                (repo / path).parent.mkdir(parents=True, exist_ok=True)
                (repo / path).touch()
            git(repo, "add", "-f", ".")
            git(repo, "commit", "-qm", "no root config")
            before = keys(repo, "gate")
            before_bins = binary_key(repo)
            self.assertTrue(before_bins.startswith("key=spock-bins-"), before_bins)
            configs = ("spock.toml", ".cargo/config.toml", ".cargo/config")
            for path in configs + configs:
                (repo / path).parent.mkdir(parents=True, exist_ok=True)
                change = "edit" if (repo / path).exists() else "add"
                (repo / path).write_text(f"# {change} configuration")
                git(repo, "add", "-f", path)
                git(repo, "commit", "-qm", path)
                after = keys(repo, "gate")
                after_bins = binary_key(repo)
                for suite in ("diffo", "spock", "spockir", "surface", "tlc-certificates", "verdicts"):
                    with self.subTest(change=change, path=path, cache=suite):
                        self.assertNotEqual(before[suite], after[suite])
                with self.subTest(change=change, path=path, cache="spock-bins"):
                    self.assertNotEqual(before_bins, after_bins)
                before, before_bins = after, after_bins

    def test_pipeline(self):
        self.check_keys("pipeline", "pipeline", [
            "formal/Surface/Surface/Syntax.lean",
            "tools/surface/cases/case0001.spock",
        ], ["tlc/run.sh", "docs/STATUS.md",
            "formal/Discipline/Discipline.lean",
            "formal/Interop/Veil/InteropVeil.lean"])

    def test_gate(self):
        self.check_keys("gate", "tree-sitter", [
            "root.spock", "research/pure-traits/effect_attempt.spock", "docs/new.spock", "paper/new.spock",
        ], ["research/notes.md"])

    def test_parser_roundtrip_includes_direct_and_nested_specs(self):
        self.check_keys("gate", "parser-roundtrip", [
            "ci/test.spock", "ci/a/test.spock",
            "formal/test.spock", "formal/a/b/test.spock",
            "spock/test.spock", "spock/a/test.spock",
        ], ["test.spock", "docs/test.spock", "ci/test.spock.txt"])

    def test_gate_paths(self):
        # The spock suite reads only what its gate filter lists: another merge into main
        # that touches Lean leaves its key, and so its memo, as it was.
        self.check_keys("gate", "spock", [
            "spock/crates/spock_engine/src/lib.rs", "ci/determinism.py", ".github/workflows/spock.yml",
            "README.md", "docs/readme/lost_update_run.jsonl", "tools/spock/ir_dump.rs", "justfile",
        ], ["formal/Pipeline/Pipeline.lean", "ci/elabdiff.py", "docs/STATUS.md"])

    def test_lean_queue_inputs(self):
        # A main push skips the Pipeline build only while everything it reads is unchanged.
        self.check_keys("gate", "lean-queue", [
            "formal/Pipeline/Pipeline.lean", "formal/TypedTLA/lakefile.toml",
            ".github/actions/pipeline-build/action.yml", ".github/workflows/lean-queue.yml",
        ], ["spock/crates/spock/src/main.rs", "ci/elabdiff.py", "docs/STATUS.md"])

    def test_lean_and_review_memos(self):
        self.check_keys("gate", "lean", [
            "formal/Composed/Composed.lean",
            "ci/lean_axioms.py",
        ], ["spock/crates/spock_engine/src/lib.rs", "README.md"])
        self.check_keys("gate", "review", [
            "formal/Pipeline/Pipeline.lean",
            "REVIEW.md",
        ], ["spock/crates/spock_engine/src/lib.rs", "README.md"])

    def test_gate_never_memoizes_base_dependent_or_source_checkout_suites(self):
        # spec-freeze depends on BASE, and both spec-freeze and invocation-cover
        # check out $SOURCE rather than HEAD; memoizing them on HEAD would poison merges.
        # A push may record the commit that passed (SOURCE is HEAD there), nothing else may.
        from test_workflow_env import workflows
        gate = Path(".github/workflows/gate.yml").read_text()
        lookups = "".join(re.findall(r"memo\.py lookup [^\n]*", gate))
        remember = workflows()[".github/workflows/gate.yml"]["jobs"]["remember"]["steps"]
        for suite in ("spec-freeze", "invocation-cover"):
            self.assertNotIn(f"--suite {suite}", lookups)
            self.assertNotIn(f"memo-{suite}-", gate)
            upload, = [s for s in remember
                       if s.get("with", {}).get("name") == f"passed-{suite}"]
            self.assertIn("github.event_name == 'push'", upload["if"])

    def test_spock_memo_never_recorded_from_pull_request(self):
        # spock-rust-tests runs crate-selected subsets on pull_request, so memo-spock-*
        # must only be uploaded from non-PR events where rust_test_select fails open.
        from test_workflow_env import workflows
        remember = workflows()[".github/workflows/gate.yml"]["jobs"]["remember"]["steps"]
        spock_upload, = [
            s for s in remember
            if s.get("with", {}).get("name", "").startswith("memo-spock-")
        ]
        self.assertIn("github.event_name != 'pull_request'", spock_upload["if"])

    def test_proof_cert_inputs(self):
        # proof_certs.sh runs from spock/. Include sibling modules imported by
        # the dynamically selected ranking specs, not just literal filenames.
        script = Path("ci/proof_certs.sh")
        inputs = {str(script), "ci/rank/timing.sh"}
        for directory in re.findall(r"\.\./(ci/[\w/-]+)/[^\s]*\.spock", script.read_text()):
            inputs.update(str(path) for path in Path(directory).glob("*.spock"))
        self.assertIn("ci/rank/sfr.spock", inputs)
        self.check_keys("gate", "spock", sorted(inputs), [])

    def test_fragment_key_is_the_hash_ci_fragment_inputs_defines(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            git(repo, "init", "-q")

            def commit(path, text):
                (repo / path).parent.mkdir(parents=True, exist_ok=True)
                (repo / path).write_text(text)
                git(repo, "add", "-f", path)
                git(repo, "commit", "-qm", path)
                output = subprocess.check_output(
                    [sys.executable, Path("ci/memo.py").resolve(), "key", "--suite", "fragment"],
                    cwd=repo, text=True).strip()
                previous = os.getcwd()
                os.chdir(repo)
                try:
                    self.assertEqual(output, fragment_inputs.inputs("HEAD")[0])
                finally:
                    os.chdir(previous)
                return output

            key = commit("justfile", "base")
            for path in ("docs/F0001-design.md", "docs/research/note.md", "formal/experimental/f0/A.lean",
                         "spock/crates/spock/src/source_certificate.rs"):
                with self.subTest(omitted=path):
                    self.assertEqual(commit(path, "omitted"), key)
            # Files that the generic memo excludes or that no suite filter lists still count.
            for path in ("README.md", "docs/STATUS.md", "research/x.txt", "ci/fragment.py",
                         ".github/workflows/fragment.yml", "spock/Cargo.lock"):
                with self.subTest(input=path):
                    after = commit(path, "changed")
                    self.assertNotEqual(after, key)
                    key = after

    def test_fragment_trusts_only_markers_from_main(self):
        def found(suite, branch):
            run = {"id": 7, "head_branch": branch, "repository_id": 1, "head_repository_id": 1}
            body = json.dumps({"artifacts": [{"name": f"memo-{suite}-k", "workflow_run": run}]})
            env = {"GITHUB_REPOSITORY": "o/r", "GH_TOKEN": "t"}
            with patch.dict(os.environ, env), patch.object(
                    memo.urllib.request, "urlopen", return_value=io.BytesIO(body.encode())):
                return memo.recorded_by(f"memo-{suite}-k") is not None

        self.assertTrue(found("fragment", "main"))
        for branch in ("codex/lane", "gh-readonly-queue/main/pr-1", None):
            with self.subTest(branch=branch):
                self.assertFalse(found("fragment", branch))
        self.assertTrue(found("spock", "codex/lane"))

    def check_keys(self, workflow, suite, inputs, excluded):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)

            def commit():
                git(repo, "add", "-f", ".")
                git(repo, "commit", "-qm", "fixture")

            paths = inputs + excluded
            git(repo, "init", "-q")
            for path in paths:
                (repo / path).parent.mkdir(parents=True, exist_ok=True)
                (repo / path).write_text("before")
            commit()
            before = keys(repo, workflow)[suite]
            for path in paths:
                (repo / path).write_text("after")
                commit()
                after = keys(repo, workflow)[suite]
                with self.subTest(path=path, suite=suite):
                    if path in inputs:
                        self.assertNotEqual(before, after)
                    else:
                        self.assertEqual(before, after)
                before = after


if __name__ == "__main__":
    unittest.main()
