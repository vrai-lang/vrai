"""Behavioral tests for git-pathspec suite filters in Gate, strict acceptance, and B3."""

import os
from pathlib import Path
import runpy
import subprocess
import tempfile
import unittest

from filters_check import covered, lake_deps, parse_filters
from test_workflow_env import workflows

ROOT = Path(__file__).resolve().parents[1]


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
            self.coverage_guard = out.pop("coverage-guard")
            self.family = out.pop("f0-family", "false")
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

    def test_the_coverage_guard_runs_when_the_automatic_route_changes(self):
        frontend = "formal/experimental/f0/frontend"
        cases = {
            f"{frontend}/cli/check.py": "true",
            f"{frontend}/cli/a_new_table.tsv": "true",
            f"{frontend}/v11_cert/V11Hint.lean": "true",
            f"{frontend}/statement_v11/RankingStatementV11.lean": "true",
            "formal/experimental/semantics/SemEval.lean": "true",
            "formal/Surface/lean-toolchain": "true",
            "spock/crates/spock/src/source_certificate.rs": "true",
            "spock/crates/spock_engine/src/search.rs": "true",
            "spock/crates/spock_types/src/lib.rs": "true",
            "spock/crates/spock_syntax/src/lib.rs": "true",
            "spock/crates/spock_ir/Cargo.toml": "true",
            "spock/Cargo.lock": "true",
            "spock/rust-toolchain.toml": "true",
            "spock/specs/new.spock": "true",
            "ci/coverage_guard/guard.py": "true",
            ".github/workflows/coverage-guard.yml": "true",
            ".github/workflows/gate.yml": "true",
            "spock/crates/spock_wasm/src/lib.rs": "false",
            "spock/editors/tree-sitter/grammar.js": "false",
            "formal/Pipeline/Pipeline.lean": "false",
            "formal/experimental/f0/census/files.tsv": "false",
            "docs/review/review-guide.md": "false",
        }
        for path, expected in cases.items():
            for event in ("pull_request", "merge_group"):
                with self.subTest(path=path, event=event):
                    self.eval_single_file(path, event)
                    self.assertEqual(self.coverage_guard, expected)

    def test_family_controls_follow_the_library_parser_and_fixtures(self):
        frontend = "formal/experimental/f0/frontend"
        cases = {
            f"{frontend}/v11_family/FamilyShape.lean": "true",
            f"{frontend}/v11_family/targets.tsv": "true",
            f"{frontend}/v11_number/NumberStatementV11.lean": "true",
            f"{frontend}/v11_sym/build.py": "true",
            "formal/experimental/f0/census/files.tsv": "true",
            "formal/Surface/Surface/Syntax.lean": "true",
            "spock/specs/barrier.spock": "true",
            "spock/crates/spock_types/examples/surface_ast_dump.rs": "true",
            ".github/workflows/f0-family.yml": "true",
            ".github/workflows/gate.yml": "true",
            "formal/Pipeline/Pipeline.lean": "false",
            "README.md": "false",
        }
        for path, expected in cases.items():
            for event in ("pull_request", "merge_group"):
                with self.subTest(path=path, event=event):
                    self.eval_single_file(path, event)
                    self.assertEqual(self.family, expected)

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
             {"invocation-cover": "true", "spock-perf": "true", "strict": "true", "b3": "false"}),
            ("spock.toml",
             {"invocation-cover": "true", "spock-perf": "true", "strict": "false", "b3": "false"}),
            ("spock/crates/spock/src/certified_strict.rs",
             {"invocation-cover": "true", "spock-perf": "false", "strict": "true", "b3": "true"}),
        ]
        for path, expected in cases:
            with self.subTest(path=path):
                self.assertEqual(self.eval_single_file(path, "pull_request"), expected)

    def strict_decisions(self, paths: list[str]) -> dict[str, str]:
        """Strict acceptance's answer to a push that changes each path alone."""
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)
            git(repo, "init", "-q")
            git(repo, "commit", "-qm", "base", "--allow-empty")
            decisions = {}
            for path in paths:
                base = git(repo, "rev-parse", "HEAD")
                target = repo / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text("changed\n")
                git(repo, "add", "-f", path)
                git(repo, "commit", "-qm", path)
                head = git(repo, "rev-parse", "HEAD")
                decisions[path] = run_filter(repo, self.strict_script, base, head, "push")["strict"]
            return decisions

    def test_what_the_cold_strict_build_opens_triggers_it(self):
        f0029 = ROOT / "ci/experimental/f0029"
        pinned = {line.split()[1] for name in ("sources.sha256", "anchor.sha256")
                  for line in (f0029 / name).read_text().splitlines()}
        readiness = runpy.run_path(str(ROOT / "formal/experimental/f0029/rust_search_readiness.py"))
        refusals = runpy.run_path(str(ROOT / "formal/experimental/deadlock/refusals.py"))
        staged = [case[0] for case in readiness["MODELS"].values()]
        staged += [readiness["SOURCE"], refusals["HANDSHAKE"], refusals["HALT"]]
        inputs = pinned | {str(path.relative_to(ROOT)) for path in staged}
        inputs |= {str(path.relative_to(ROOT)) for path in ROOT.glob("spock/crates/*/Cargo.toml")}
        inputs |= {"ci/experimental/f0029/sources.sha256", "ci/experimental/f0029/anchor.sha256",
                   "ci/experimental/f0029/anchor.py", "ci/experimental/f0029/gate.py",
                   ".cargo/config.toml"}
        # Pathspecs under formal/ name directories, so one pinned file per directory is enough.
        samples = {str(Path(path).parent) if path.startswith("formal/") else path: path
                   for path in sorted(inputs)}
        inputs = set(samples.values())
        missed = [path for path, run in self.strict_decisions(sorted(inputs)).items() if run != "true"]
        self.assertEqual(missed, [])

    def test_specs_the_shards_read_from_a_frozen_revision_do_not_trigger_strict(self):
        paths = ["spock/specs/paxos.spock", "spock/examples/order_pipeline.spock", "spock.toml"]
        self.assertEqual(self.strict_decisions(paths), dict.fromkeys(paths, "false"))


class GateCargoFilters(unittest.TestCase):
    """ci/memo.py keys these suites on their filters, so a missing input is skipped on main too."""

    def test_suites_that_build_in_spock_list_its_workspace_files(self):
        filters = parse_filters((ROOT / ".github/workflows/gate.yml").read_text())
        for suite in ("parser-roundtrip", "tree-sitter"):
            for path in ("spock/Cargo.toml", "spock/Cargo.lock", "spock/rust-toolchain.toml"):
                with self.subTest(suite=suite, path=path):
                    self.assertTrue(covered(path, filters[suite]))


class VerdictsPushPaths(unittest.TestCase):
    """The full verdicts run is not a gate: only these paths start it on main."""

    def test_the_paths_cover_what_the_job_builds(self):
        workflow = workflows()[".github/workflows/verdicts.yml"]
        paths = workflow.get("on", workflow.get("true"))["push"]["paths"]
        packages = set()
        lake_deps("Pipeline", packages)
        needed = {f"formal/{package}/" for package in packages}
        needed |= {step["uses"].removeprefix("./") + "/" for step in workflow["jobs"]["verdicts"]["steps"]
                   if str(step.get("uses", "")).startswith("./")}
        needed |= {"spock/Cargo.toml", "spock/Cargo.lock", "spock/rust-toolchain.toml"}
        self.assertEqual(sorted(path for path in needed if not covered(path, paths)), [])


if __name__ == "__main__":
    unittest.main()
