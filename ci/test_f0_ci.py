"""Contracts outside the proof planners, including the record job allowlist."""
import ast
from fnmatch import fnmatchcase
from hashlib import sha256
import os
import re
import subprocess
import tarfile
import tempfile
import tomllib
from pathlib import Path
import unittest
from unittest.mock import patch

import f0_runs

from test_workflow_env import workflows


class F0Workflows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = workflows()
        cls.proofs = cls.files[".github/workflows/f0-proofs.yml"]

    def test_just_download_failure_requires_a_working_install(self):
        steps = self.files[".github/workflows/review-index.yml"]["jobs"]["index"]["steps"]
        downloads = [s for s in steps if s.get("uses", "").startswith("extractions/setup-just@")]
        self.assertEqual(len(downloads), 1, "the index needs its own just setup to recover from a download failure")
        download, = downloads
        self.assertTrue(download.get("continue-on-error"), "a release download failure stops the index before setup")
        fallback, = [s for s in steps if s.get("if") == f"steps.{download['id']}.outcome == 'failure'"]
        self.assertFalse(fallback.get("continue-on-error"))
        # An old just on PATH must not mask a failed or incomplete install.
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            paths = root / "paths"
            for status in (1, 0):
                with self.subTest(installer_exit=status):
                    paths.write_text("")
                    script = f"cargo() {{ return {status}; }}\njust() {{ return 0; }}\n" + fallback["run"]
                    result = subprocess.run(["bash", "-ec", script], cwd=root, capture_output=True,
                                            env=dict(os.environ, GITHUB_PATH=str(paths), RUNNER_TEMP=temp))
                    self.assertNotEqual(result.returncode, 0)
                    self.assertEqual(paths.read_text(), "")

    def test_full_run_only_by_hand_or_every_four_hours(self):
        events = self.proofs.get("on", self.proofs.get("true"))
        self.assertEqual(set(events), {"workflow_dispatch", "schedule"})
        self.assertEqual(events["schedule"], [{"cron": "17 */4 * * *"}])
        self.assertIn("all suites", self.proofs["env"]["RUN"])
        smoke = self.files[".github/workflows/f0-smoke.yml"]
        self.assertEqual(smoke.get("on", smoke.get("true"))["push"]["branches"], ["main"])

    def test_skipped_coordination_does_not_skip_requested_matrices(self):
        # A skipped ancestor makes the implicit success() false even if build passed.
        matrices = {"proofs": ("record", "prove", "prepare", "pieces", "assemble", "summary"),
                    "baseline": ("shard", "summary"), "cli": ("exercise", "rank")}
        for workflow, jobs in matrices.items():
            for name in jobs:
                with self.subTest(workflow=workflow, job=name):
                    job = self.files[f".github/workflows/f0-{workflow}.yml"]["jobs"][name]
                    self.assertIn("!cancelled() && needs.build.result == 'success'", job.get("if", ""))

    def decides(self):
        """The files that decide what the automatic proposer proposes and proves, from its own list."""
        sym = Path("formal/experimental/f0/frontend/v11_sym")
        policy = ast.parse((sym / "auto/policy.py").read_text())
        names, = [ast.literal_eval(n.value) for n in policy.body if isinstance(n, ast.Assign)
                  and getattr(n.targets[0], "id", None) == "DECIDES"]
        return [os.path.normpath(sym / name) for name in names]

    def test_changes_to_proof_writers_and_audits_check_the_general_form(self):
        workflow = self.files[".github/workflows/general-form.yml"]
        paths = workflow.get("on", workflow.get("true"))["pull_request"]["paths"]
        front = "formal/experimental/f0/frontend/"
        audits = [front + name for name in ("v11_sym/SymAudit.lean", "v11_sym/SymGeneral.lean", "v11_sym/SymGrammar.lean",
                                            "v11_sym/SymRead.lean", "v11_sym/SymSpan.lean", "v11_sym/SymTerm.lean",
                                            "v11_sym/general.py", "v11_cert/V11FastAudit.lean", "v11/V11Audit.lean")]
        for path in self.decides() + audits + [front + "v11_sym/auto/controls.py"]:
            with self.subTest(path=path):
                self.assertTrue(Path(path).is_file())
                # GitHub's * stops at a slash and fnmatch's does not.
                self.assertTrue(any(fnmatchcase(path, p) and path.count("/") == p.count("/") for p in paths))
        self.assertIn('"$F0/tools" needless', workflow["jobs"]["check"]["steps"][-1]["run"])

    def test_daily_and_search_changes_always_run_the_full_corpus(self):
        workflow = self.files[".github/workflows/f0-corpus.yml"]
        events = workflow.get("on", workflow.get("true"))
        self.assertEqual(events["schedule"], [{"cron": "37 9 * * *"}])
        self.assertEqual(events["push"]["branches"], ["main"])
        job = workflow["jobs"]["baseline"]
        self.assertEqual(job["uses"], "./.github/workflows/f0-baseline.yml")
        self.assertEqual(job["with"], {"run": "baseline", "sha": "${{ github.sha }}"})
        self.assertIn("startsWith(inputs.run, 'baseline ')", self.proofs["jobs"]["baseline"]["if"])
        front = Path("formal/experimental/f0/frontend")
        inputs = self.decides() + [
            front / "cli/check.py", front / "cli/induction.py", front / "v11/V11Limits.lean", front / "v11/V11Search.lean",
            Path("spock/crates/spock/src/source_certificate/run_limits.rs")]
        for path in inputs:
            self.assertTrue(any(fnmatchcase(os.path.normpath(path), p) for p in events["push"]["paths"]), path)

    def test_cli_exercise_slots(self):
        cli = self.files[".github/workflows/f0-cli.yml"]["jobs"]
        self.assertEqual(cli["exercise"]["strategy"]["max-parallel"], 20)

    def test_record_never_restores_or_shares_a_group(self):
        self.assertNotIn("concurrency", self.proofs)
        jobs = self.proofs["jobs"]
        self.assertEqual(jobs["scan-logs"]["if"], "always()")
        self.assertIn("!contains(inputs.run, 'record:')", jobs["request"]["if"])
        self.assertEqual(jobs["supersede"]["needs"], ["request"])
        self.assertEqual(jobs["schedule"]["if"], "github.event_name == 'schedule'")
        for name in ("record", "build"):
            steps = jobs[name]["steps"]
            lean, = [s for s in steps if s.get("uses") == "./.github/actions/f0-lean"]
            self.assertEqual(lean["with"]["library"], "false")
            self.assertEqual(lean["with"]["cache"], "false" if name == "record"
                             else "${{ !contains(inputs.run, 'record:') && inputs.run != 'record' }}")
            for step in steps:
                if step.get("uses") == "./.github/actions/f0-build":
                    self.assertEqual(name, "build")
                    condition = "steps.plan.outputs.records == '[]'"
                    if step["with"]["product"] == "engines":
                        condition += " && steps.plan.outputs.compared != '[]'"
                    self.assertEqual(step["if"], condition)

    def test_record_inputs_are_independent_of_feedback(self):
        jobs = self.proofs["jobs"]
        record = jobs["record"]
        self.assertEqual(record["strategy"]["matrix"], {"include": "${{ fromJSON(needs.build.outputs.records) }}"})
        self.assertEqual(jobs["build"]["outputs"]["records"], "${{ steps.plan.outputs.records }}")
        self.assertEqual(set(self.proofs["env"]), {"RUN"})
        self.assertEqual(self.proofs["env"]["RUN"], "${{ github.event_name == 'schedule' && 'all suites' || inputs.run }}")
        for section in [record, *record["steps"]]:
            for key in ("runs-on", "env", "uses", "with"):
                for expression in re.findall(r"\$\{\{(.*?)\}\}", str(section.get(key))):
                    self.assertIn(expression.strip(), {"matrix.requests", "matrix.id", "runner.temp"})
        tests, = [step for step in jobs["build"]["steps"] if "just hosted-test" in step.get("run", "")]
        self.assertEqual(tests.get("if"), "steps.plan.outputs.records == '[]'")

    def test_dispatch_matches_full_case_sensitive_work_and_only_older_attempt_one(self):
        script = self.proofs["jobs"]["request"]["steps"][0]["run"]

        def marker(run, ref="refs/heads/topic"):
            with tempfile.TemporaryDirectory() as temp:
                output = Path(temp) / "key"
                subprocess.run(["bash", "-eo", "pipefail", "-c", script], check=True,
                               env=dict(os.environ, RUN=run, GITHUB_REF=ref, GITHUB_OUTPUT=str(output), EXPECTED=""))
                return "request " + output.read_text().strip().removeprefix("key=")

        key = marker("cli A")
        names = {1: key, 2: marker("cli a"), 3: marker("cli B"), 4: marker("baseline A"),
                 5: marker("cli A", "refs/heads/Topic"), 6: key, 7: "record (record-0)", 8: key, 9: key, 10: key, 0: key}
        runs = [dict(id=i, run_number=i, event="workflow_dispatch", status="in_progress",
                     head_branch="other" if i == 8 else "topic", run_attempt=2 if i == 6 else 1) for i in names]

        def api(endpoint):
            if endpoint.startswith("actions/workflows/"):
                return {"workflow_runs": runs}
            number = int(endpoint.split("/")[2])
            if "jobs" in endpoint:
                jobs = [{"name": names[number], "conclusion": "success"}]
                if number == 0:  # the scan can still be running on a cancelled dispatch
                    jobs.append({"name": "build", "conclusion": "cancelled"})
                return {"jobs": jobs}
            return next(r for r in runs if r["id"] == number)

        with patch.dict(os.environ, GITHUB_RUN_ID="9", GITHUB_REF_NAME="topic", GITHUB_REPOSITORY="o/r"), \
                patch("f0_runs.api", api), patch("subprocess.run", return_value=subprocess.CompletedProcess([], 0)) as gh:
            f0_runs.supersede(9, key)
            # 10 has already published its marker when 9 starts. Never cancel the newer run.
            self.assertEqual([c.args[0][3] for c in gh.call_args_list], ["1", "9"])

    def test_schedule_retries_a_transient_github_failure_before_repeating_work(self):
        with patch.dict(os.environ, GITHUB_REPOSITORY="o/r"), patch("subprocess.check_output", side_effect=[
                subprocess.TimeoutExpired("gh", 10), b'{"workflow_runs":[{"run_number":1,"head_sha":"old"}]}']):
            self.assertFalse(f0_runs.scheduled(2, "old"))

    def test_schedule_checks_previous_head_and_both_sides_of_renames(self):
        runs = {"workflow_runs": [dict(run_number=3, head_sha="now"), dict(run_number=2, head_sha="old")]}
        with patch("f0_runs.api", return_value=runs):
            self.assertFalse(f0_runs.scheduled(3, "old"))
            self.assertTrue(f0_runs.scheduled(2, "old"))
        front = f0_runs.FRONT
        unused = [dict(filename=front + path) for path in ["ledger/general.py", "cli/check.py", "v11_sym/origin/README.md"]]
        for files, expected in [(unused, False), (unused * 100, True),
                                ([dict(filename="README.md", previous_filename=front + "v11_rank/rank.py")], True),
                                ([dict(filename=front + "review_v11/README.md")], True),
                                ([dict(filename=front + "v11_sym/suites/999-extra.json")], True),
                                ([dict(filename="spock/crates/spock_engine/src/lib.rs")], True),
                                ([dict(filename="spock/crates/spock_types/Cargo.toml")], True)]:
            with patch("f0_runs.api", side_effect=[runs, dict(status="ahead", files=files)]):
                self.assertEqual(f0_runs.scheduled(3, "now"), expected)

    def test_schedule_follows_every_crate_of_the_engine(self):
        # The reader controls run `spock check --json` and `spock trace`, so any crate in the program can change what they see.
        crates = Path("spock/crates")
        linked = tomllib.loads((crates / "spock/Cargo.toml").read_text())["dependencies"]
        names = {"spock", *(name for name in linked if (crates / name).is_dir())}
        self.assertLessEqual({"spock", "spock_check", "spock_engine", "spock_report", "spock_trace"}, names)
        for name in sorted(names):
            with self.subTest(crate=name):
                self.assertTrue(f0_runs.relevant(f"spock/crates/{name}/src/lib.rs"))

    def test_input_keys_follow_sources_recipes_and_embedded_commit(self):
        script = self.files[".github/actions/f0-build/action.yml"]["runs"]["steps"][0]["run"]
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            output = root / "output"

            def change(name):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text("change")
                subprocess.run(["git", "add", name], cwd=root, check=True)
                subprocess.run(["git", "-c", "user.name=Test", "-c", "user.email=test@example.org",
                                "commit", "-qm", "fixture"], cwd=root, check=True)

            def key(product):
                output.write_text("")
                subprocess.run(["bash", "-c", script], cwd=root, check=True, env=dict(
                    os.environ, PRODUCT=product, RUNNER_OS="Linux", RUNNER_ARCH="X64", ImageOS="ubuntu24",
                    ImageVersion="1", GITHUB_WORKSPACE=temp, GITHUB_OUTPUT=str(output)))
                return output.read_text().strip()

            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            change("spock/Cargo.lock")
            cli, dump, engines, lean = key("spock"), key("dump"), key("engines"), key("proofs")
            change("README.md")
            self.assertNotEqual(cli, key("spock"))
            self.assertEqual(dump, key("dump"))
            self.assertEqual(engines, key("engines"))
            self.assertEqual(lean, key("proofs"))
            change("spock/.cargo/config.toml")
            self.assertNotEqual(dump, key("dump"))
            self.assertNotEqual(engines, key("engines"))
            engines = key("engines")
            change(f0_runs.FRONT + "v11/controls/imports/justfile")
            self.assertNotEqual(engines, key("engines"))
            for name in ["formal/Surface/Surface/Json.lean", f0_runs.FRONT + "v11_rank/RankHint.lean",
                         "formal/experimental/f0/cache_build.py", ".github/actions/f0-build/build.sh"]:
                previous = key("proofs")
                change(name)
                self.assertNotEqual(previous, key("proofs"), name)

    def test_restore_checks_archive_and_input_key_before_extraction(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source, archive = root / "input", root / "dump.tar"
            source.write_text("program")
            with tarfile.open(archive, "w") as tar:
                tar.add(source, arcname="surface_ast_dump")
            expected = "f0-dump-input-" + sha256(archive.read_bytes()).hexdigest()

            def restore(match):
                return subprocess.run(["bash", ".github/actions/f0-build/build.sh"], capture_output=True,
                                      env=dict(os.environ, PRODUCT="dump", F0=temp, PREFIX="f0-dump-input-", MATCH=match))

            binary = root / "surface_ast_dump"
            self.assertNotEqual(restore(expected.replace("input", "other")).returncode, 0)
            self.assertFalse(binary.exists())
            self.assertEqual(restore(expected).returncode, 0)
            self.assertEqual(binary.read_text(), "program")
            binary.unlink()
            archive.write_bytes(archive.read_bytes() + b"damage")
            self.assertIn(b"Invalid f0 dump", restore(expected).stderr)
            self.assertFalse(binary.exists())
