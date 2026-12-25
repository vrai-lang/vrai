"""Behavioral tests for git-pathspec suite filters in Gate, strict acceptance, and B3."""

import os
from pathlib import Path
import subprocess
import tempfile
import unittest

from test_workflow_env import workflows


def step_script(workflow_path: str, job_name: str, step_id: str) -> str:
    steps = workflows()[workflow_path]["jobs"][job_name]["steps"]
    return next(s["run"] for s in steps if s.get("id") == step_id)


def git(repo: Path, *args: str) -> str:
    return subprocess.check_output(
        ["git", "-c", "user.name=Fixture", "-c", "user.email=ci@example.org",
         "-c", "commit.gpgsign=false", *args],
        cwd=repo, text=True,
    ).strip()


def run_filter(repo: Path, script: str, base: str, head: str, event: str) -> dict[str, str]:
    output = repo / ".github_output"
    output.write_text("")
    env = {
        **os.environ,
        "BASE": base,
        "SOURCE": head,
        "GITHUB_EVENT_NAME": event,
        "GITHUB_OUTPUT": str(output),
    }
    subprocess.run(["bash", "-euo", "pipefail", "-c", script], cwd=repo, env=env, check=True)
    result = {}
    for line in output.read_text().splitlines():
        if "=" in line:
            k, v = line.split("=", 1)
            result[k] = v
    return result


class PathspecFilters(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.gate_script = step_script(".github/workflows/gate.yml", "changes", "pathspecs")
        cls.strict_script = step_script(".github/workflows/strict-acceptance.yml", "changes", "filter")
        cls.b3_script = step_script(".github/workflows/b3.yml", "changes", "filter")

    def eval_single_file(self, relpath: str, event: str = "pull_request") -> dict[str, str]:
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            git(repo, "init", "-q")
            (repo / "README.md").write_text("base\n")
            git(repo, "add", "-f", ".")
            git(repo, "commit", "-qm", "base")
            base = git(repo, "rev-parse", "HEAD")

            target = repo / relpath
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_text("changed\n")
            git(repo, "add", "-f", relpath)
            git(repo, "commit", "-qm", f"change {relpath}")
            head = git(repo, "rev-parse", "HEAD")

            out = {}
            out.update(run_filter(repo, self.gate_script, base, head, event))
            self.corpus_counts = out.pop("corpus-counts")
            if event == "pull_request":
                out.update(run_filter(repo, self.strict_script, base, head, "push"))
                out.update(run_filter(repo, self.b3_script, base, head, event))
            return out

    def test_unrelated_and_excluded_files_do_not_trigger(self):
        cases = [
            ("README.md", {"invocation-cover": "false", "spock-perf": "false", "strict": "false", "b3": "false"}),
            ("formal/experimental/f0/frontend/v11/Main.lean",
             {"invocation-cover": "false", "spock-perf": "false", "strict": "false", "b3": "false"}),
            ("spock/crates/spock/src/source_certificate.rs",
             {"invocation-cover": "false", "spock-perf": "false", "strict": "false", "b3": "false"}),
            ("spock/crates/spock_syntax/tests/roundtrip.rs",
             {"invocation-cover": "true", "spock-perf": "false", "strict": "false", "b3": "false"}),
            ("spock/crates/spock_wasm/src/lib.rs",
             {"invocation-cover": "false", "spock-perf": "false", "strict": "false", "b3": "false"}),
            ("spock/crates/spock_oracle/src/lib.rs",
             {"invocation-cover": "false", "spock-perf": "false", "strict": "false", "b3": "false"}),
            ("spock/crates/tear_spock/src/lib.rs",
             {"invocation-cover": "false", "spock-perf": "false", "strict": "false", "b3": "false"}),
            ("spock/editors/tree-sitter/grammar.js",
             {"invocation-cover": "false", "spock-perf": "false", "strict": "false", "b3": "false"}),
            ("spock/bench/perf/perf.py",
             {"invocation-cover": "false", "spock-perf": "true", "strict": "false", "b3": "false"}),
            ("spock/plugins/crosscheck.py",
             {"invocation-cover": "false", "spock-perf": "false", "strict": "false", "b3": "false"}),
            (".github/actions/spock-bins/action.yml",
             {"invocation-cover": "false", "spock-perf": "false", "strict": "false", "b3": "false"}),
        ]
        for path, expected in cases:
            with self.subTest(path=path):
                self.assertEqual(self.eval_single_file(path, "pull_request"), expected)
        # Also verify merge_group in gate.yml does not over-trigger on README or f0.
        for path in ("README.md", "formal/experimental/f0/frontend/v11/Main.lean",
                     "spock/crates/spock/src/source_certificate.rs"):
            with self.subTest(event="merge_group", path=path):
                self.assertEqual(
                    self.eval_single_file(path, "merge_group"),
                    {"invocation-cover": "false", "spock-perf": "false"},
                )

    def test_the_corpus_counts_run_when_a_model_changes(self):
        cases = {
            "spock/specs/new.spock": "true",
            "spock/examples/effects/new.spock": "true",
            "formal/Pipeline/scripts/whole_model.spock": "true",
            ".github/workflows/corpus-counts.yml": "true",
            ".github/workflows/gate.yml": "true",
            "spock/crates/spock_types/src/lib.rs": "false",
            "formal/Pipeline/Pipeline.lean": "false",
            "ci/init/roots.spock": "false",
        }
        for path, expected in cases.items():
            for event in ("pull_request", "merge_group"):
                with self.subTest(path=path, event=event):
                    self.eval_single_file(path, event)
                    self.assertEqual(self.corpus_counts, expected)

    def test_real_inputs_and_linked_crates_trigger(self):
        cases = [
            ("formal/experimental/f0029/b3.just",
             {"invocation-cover": "true", "spock-perf": "false", "strict": "true", "b3": "true"}),
            ("formal/Pipeline/Pipeline.lean",
             {"invocation-cover": "true", "spock-perf": "false", "strict": "true", "b3": "false"}),
            ("spock/crates/spock_engine/src/lib.rs",
             {"invocation-cover": "true", "spock-perf": "true", "strict": "true", "b3": "false"}),
            ("spock/crates/spock_ir/src/lib.rs",
             {"invocation-cover": "true", "spock-perf": "true", "strict": "true", "b3": "false"}),
            ("spock/crates/spock_types/src/lib.rs",
             {"invocation-cover": "true", "spock-perf": "true", "strict": "true", "b3": "false"}),
            ("spock/crates/spock_lsp/src/lib.rs",
             {"invocation-cover": "true", "spock-perf": "true", "strict": "true", "b3": "false"}),
            ("spock/crates/spock_gpu/src/lib.rs",
             {"invocation-cover": "true", "spock-perf": "true", "strict": "true", "b3": "false"}),
            ("spock/crates/spock_migrate/src/lib.rs",
             {"invocation-cover": "true", "spock-perf": "true", "strict": "true", "b3": "false"}),
            ("spock/Cargo.toml",
             {"invocation-cover": "true", "spock-perf": "true", "strict": "true", "b3": "false"}),
            ("spock/crates/spock_wasm/Cargo.toml",
             {"invocation-cover": "true", "spock-perf": "false", "strict": "false", "b3": "false"}),
            ("spock.toml",
             {"invocation-cover": "true", "spock-perf": "true", "strict": "false", "b3": "false"}),
            ("spock/crates/spock/src/certified_strict.rs",
             {"invocation-cover": "true", "spock-perf": "false", "strict": "true", "b3": "true"}),
        ]
        for path, expected in cases:
            with self.subTest(path=path):
                self.assertEqual(self.eval_single_file(path, "pull_request"), expected)


if __name__ == "__main__":
    unittest.main()
