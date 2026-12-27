"""Regression tests for the experimental fragment run and required check."""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import textwrap
import unittest

import fragment


HEAD = "a" * 40
OTHER = "b" * 40


class FragmentGate(unittest.TestCase):
    def required(self, result: str | None, checked: str = HEAD, other: str = "skipped",
                 cover: str | None = None, freeze: str | None = None, decision: str | None = "false",
                 queue: str | None = None, event: str = "merge_group",
                 perf: str | None = None, hit: bool = False, memo: str | None = None,
                 counts: str | None = None, guard: str | None = None, family: str | None = None) -> bool:
        gate = Path(".github/workflows/gate.yml").read_text()
        block = gate.split("\n  required:\n")[1].split("\n  remember:\n")[0]
        script, = re.findall(r"        run: \|\n((?:          .*\n)+)", block)
        needs = {"changes": {"result": "success"}, "spock": {"result": other}}
        if decision is not None:
            needs["changes"]["outputs"] = {"spec-freeze": decision}
        if cover is not None:
            needs["changes"]["outputs"]["invocation-cover"] = "true"
            needs["invocation-cover"] = {"result": cover}
        if freeze is not None:
            needs["changes"]["outputs"] = {"spec-freeze": "true"}
            if freeze:
                needs["spec-freeze"] = {"result": freeze}
        if queue is not None:
            needs["changes"]["outputs"]["lean-queue"] = "true"
            if queue:
                needs["lean-queue"] = {"result": queue}
        if hit:
            needs["changes"]["outputs"]["lean-queue-hit"] = "true"
        if perf is not None:
            needs["changes"]["outputs"]["spock-perf"] = "true"
            if perf:
                needs["spock-perf"] = {"result": perf}
        if memo is not None:
            needs["changes"]["outputs"]["fragment-hit"] = memo
        if counts is not None:
            needs["changes"]["outputs"]["corpus-counts"] = "true"
            needs["corpus-counts"] = {"result": counts}
        if guard is not None:
            needs["changes"]["outputs"]["coverage-guard"] = "true"
            needs["coverage-guard"] = {"result": guard}
        if family is not None:
            needs["changes"]["outputs"]["f0-family"] = "true"
            if family:
                needs["f0-family"] = {"result": family}
        if result:
            needs["fragment"] = {"result": result, "outputs": {"checked": checked}}
        completed = subprocess.run(
            ["bash", "-eo", "pipefail", "-c", textwrap.dedent(script)],
            env={**os.environ, "NEEDS": json.dumps(needs), "EXPECTED": HEAD, "EVENT": event, "BASE": OTHER},
            capture_output=True, text=True)
        self.assertIn(completed.returncode, (0, 1), completed.stderr)
        return completed.returncode == 0

    def test_exact_head_with_path_skips(self):
        self.assertTrue(self.required("success", queue="success"))
        self.assertFalse(self.required("success", queue="success", other="failure"))

    def test_invocation_changes_require_the_cover_job(self):
        self.assertTrue(self.required("success", cover="success", queue="success"))
        for result in ("skipped", "failure", "cancelled"):
            with self.subTest(result=result):
                self.assertFalse(self.required("success", cover=result, queue="success"))

    def test_model_changes_require_the_corpus_counts_before_the_merge(self):
        for event in ("pull_request", "merge_group"):
            self.assertTrue(self.required("success", counts="success", queue="success", event=event))
            for result in ("skipped", "failure", "cancelled"):
                with self.subTest(event=event, result=result):
                    self.assertFalse(self.required("success", counts=result, queue="success", event=event))
        # A push skips the job: `fragment` runs the same counts there.
        self.assertTrue(self.required("success", counts="skipped", queue="success", event="push"))

    def test_route_changes_require_the_coverage_guard_before_the_merge(self):
        for event in ("pull_request", "merge_group"):
            self.assertTrue(self.required("success", guard="success", queue="success", event=event))
            for result in ("skipped", "failure", "cancelled"):
                with self.subTest(event=event, result=result):
                    self.assertFalse(self.required("success", guard=result, queue="success", event=event))
        # Main has only what a pull request or a merge group was checked for, so a push skips the job.
        self.assertTrue(self.required("success", guard="skipped", queue="success", event="push"))

    def test_family_inputs_require_success_before_merge(self):
        for event in ("pull_request", "merge_group"):
            self.assertTrue(self.required("success", family="success", queue="success", event=event))
            for result in ("", "skipped", "failure", "cancelled"):
                with self.subTest(event=event, result=result):
                    self.assertFalse(self.required("success", family=result, queue="success", event=event))
        self.assertTrue(self.required("success", family="skipped", queue="success", event="push"))

    def test_queue_groups_that_touch_formal_require_the_lean_build(self):
        self.assertTrue(self.required("success", queue="success"))
        for result in ("", "skipped", "failure", "cancelled"):
            with self.subTest(result=result):
                self.assertFalse(self.required("success", queue=result))

    def test_the_lean_build_counts_as_passing_when_the_filter_skips_it(self):
        self.assertTrue(self.required("success"))
        self.assertFalse(self.required("success", queue="failure", event="pull_request"))
        # A pull request never runs it, so a skipped job is not a failure there.
        self.assertTrue(self.required("success", queue="skipped", event="pull_request"))

    def test_main_pushes_require_the_lean_build_unless_its_inputs_passed(self):
        self.assertTrue(self.required("success", queue="success", event="push"))
        # The push's own diff does not matter: an unchanged, never-passed tree must still build.
        self.assertFalse(self.required("success", event="push"))
        for result in ("", "skipped", "failure", "cancelled"):
            with self.subTest(result=result):
                self.assertFalse(self.required("success", queue=result, event="push"))
        for event in ("push", "merge_group"):
            with self.subTest(event=event):
                self.assertTrue(self.required("success", queue="skipped", event=event, hit=True))
                self.assertFalse(self.required("success", queue="failure", event=event, hit=True))

    def test_formal_changes_require_the_spec_freeze_job(self):
        self.assertTrue(self.required("success", freeze="success"))
        for result in ("", "skipped", "failure", "cancelled"):
            with self.subTest(result=result):
                self.assertFalse(self.required("success", freeze=result))

    def test_missing_freeze_decision_blocks_required(self):
        for decision in (None, "", "unknown"):
            with self.subTest(decision=decision):
                self.assertFalse(self.required("success", decision=decision))

    def test_no_missing_or_skipped_fragment_on_main_push(self):
        for result in (None, "skipped", "pending", "in_progress", "failure", "cancelled"):
            with self.subTest(result=result):
                self.assertFalse(self.required(result, event="push", queue="success"))

    def test_main_push_may_skip_the_fragment_only_on_a_memo_hit(self):
        self.assertTrue(self.required("skipped", event="push", queue="success", memo="true"))
        for memo in (None, "", "false", "unknown"):
            with self.subTest(memo=memo):
                self.assertFalse(self.required("skipped", event="push", queue="success", memo=memo))
        for result in (None, "failure", "cancelled"):
            with self.subTest(result=result):
                self.assertFalse(self.required(result, event="push", queue="success", memo="true"))
        self.assertFalse(self.required("success", OTHER, event="push", queue="success", memo="true"))

    def test_fragment_may_skip_on_pull_request_and_merge_group(self):
        self.assertTrue(self.required("skipped", event="pull_request"))
        self.assertTrue(self.required("skipped", event="merge_group"))
        # A failed fragment still blocks required on any event.
        self.assertFalse(self.required("failure", event="pull_request"))
        self.assertFalse(self.required("failure", event="merge_group"))
        self.assertFalse(self.required("failure", event="push", queue="success"))

    def test_spock_perf_required_on_main_push_and_skippable_on_pr_and_queue(self):
        for event in ("pull_request", "merge_group"):
            with self.subTest(event=event):
                self.assertTrue(self.required("skipped", event=event, perf="skipped"))
                self.assertFalse(self.required("skipped", event=event, perf="failure"))
        self.assertTrue(self.required("success", event="push", perf="success", queue="success"))
        for bad in ("", "skipped", "failure", "cancelled"):
            with self.subTest(bad=bad):
                self.assertFalse(self.required("success", event="push", perf=bad, queue="success"))

    def test_no_empty_or_stale_success(self):
        for sha in ("", OTHER):
            with self.subTest(sha=sha):
                self.assertFalse(self.required("success", sha))


class FragmentBuild(unittest.TestCase):
    def test_merge_group_revision_flows_to_the_required_check(self):
        workflows = Path(".github/workflows")
        gate = (workflows / "gate.yml").read_text()
        self.assertIn("  merge_group:\n    types: [checks_requested]", gate)
        self.assertIn("base: ${{ github.event.merge_group.base_sha }}", gate)
        self.assertIn("ref: ${{ github.event.merge_group.head_sha }}", gate)
        expected, = re.findall(r"EXPECTED: (.*)", gate)
        self.assertIn("github.event.merge_group.head_sha", expected)
        for name in ("gate", "spec-freeze", "invocation-cover"):
            workflow = (workflows / f"{name}.yml").read_text()
            self.assertIn(f"SOURCE: {expected}", workflow, name)
            if name in ("gate", "spec-freeze"):
                self.assertRegex(workflow, r"BASE: .*github.event.merge_group.base_sha")
        fragment_wf = (workflows / "fragment.yml").read_text()
        self.assertIn("github.event.merge_group.head_sha", fragment_wf)
        self.assertIn("schedule", fragment_wf)

    def test_lean_queue_job_runs_on_main_pushes_and_merge_groups_never_on_pull_requests(self):
        gate = Path(".github/workflows/gate.yml").read_text()
        job = gate.split("\n  lean-queue:\n")[1].split("\n\n", 1)[0]
        self.assertIn("needs: changes", job)
        condition = " ".join(job.split("if: >-\n")[1].split("permissions:")[0].split())
        self.assertEqual(condition,
                         "(github.event_name == 'push' || (github.event_name == 'merge_group' && "
                         "needs.changes.outputs.lean-queue == 'true')) && "
                         "needs.changes.outputs.lean-queue-hit != 'true'")
        # Only a passing build records its inputs, so a failed tree builds again.
        remember = gate.split("\n  remember:\n")[1].split("\n  scan-logs:", 1)[0]
        self.assertRegex(remember, r"needs: \[.*\blean-queue\b.*\]")
        self.assertRegex(remember, r"if: needs\.lean-queue\.result == 'success'\n.*\n.*\n"
                                   r" +name: memo-lean-queue-")
        self.assertIn("uses: ./.github/workflows/lean-queue.yml", job)
        self.assertIn("lean-queue: ${{ steps.filter.outputs.lean-queue }}", gate)
        required = gate.split("\n  required:\n")[1].split("runs-on:", 1)[0]
        self.assertRegex(required, r"needs: \[.*\blean-queue\b.*\]")
        paths = gate.split("            lean-queue:\n")[1].split("            parser-roundtrip:", 1)[0]
        for path in ('"formal/**"', '".github/actions/pipeline-build/**"',
                     '".github/workflows/lean-queue.yml"', '".github/workflows/gate.yml"'):
            self.assertIn(path, paths)

    def test_fragment_builds_on_main_pushes_unless_its_inputs_passed(self):
        gate = Path(".github/workflows/gate.yml").read_text()
        job = gate.split("\n  fragment:\n")[1].split("\n\n", 1)[0]
        self.assertIn("if: github.event_name == 'push' && needs.changes.outputs.fragment-hit != 'true'\n", job)
        # Pull requests and merge groups never look the fragment up.
        lookup = gate.split("        id: fragment-memo\n")[1].split("      - name:", 1)[0]
        self.assertIn("if: github.event_name == 'push'\n", lookup)
        self.assertIn("run: python3 ci/memo.py lookup --suite fragment\n", lookup)
        for output in ("fragment-hit", "fragment-key"):
            self.assertIn(f"{output}: ${{{{ steps.fragment-memo.outputs.{output} }}}}", gate)
        # Only a build that passed on this run's own commit records the key.
        remember = gate.split("\n  remember:\n")[1].split("\n  scan-logs:", 1)[0]
        self.assertRegex(remember, r"needs: \[.*\bfragment\b.*\]")
        self.assertIn(
            "      - if: needs.fragment.result == 'success' && needs.fragment.outputs.checked == github.sha\n"
            "        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02 # v4.6.2\n"
            "        with:\n"
            "          name: memo-fragment-${{ needs.changes.outputs.fragment-key }}\n", remember)
        # The nightly build stays unconditional.
        self.assertNotIn("memo.py", Path(".github/workflows/fragment.yml").read_text())

    def test_a_newer_main_push_does_not_interrupt_a_running_gate(self):
        gate = Path(".github/workflows/gate.yml").read_text()
        block = gate.split("\nconcurrency:\n")[1].split("\npermissions:", 1)[0]
        # Main shares a group, but only lanes cancel a running job.
        lanes = ("(startsWith(github.head_ref || github.ref_name, 'codex/') || "
                 "startsWith(github.head_ref || github.ref_name, 'claude/'))")
        flat = " ".join(block.split())
        self.assertIn(lanes + " && 'first' || format('{0}-{1}', github.run_id, github.run_attempt)", flat)
        self.assertTrue(flat.endswith(lanes + " }}"), flat)

    def test_lean_queue_build_is_trimmed_bounded_and_saves_only_on_main(self):
        workflow = Path(".github/workflows/lean-queue.yml").read_text()
        build = workflow.split("\n  build:\n")[1].split("\n  scan-logs:", 1)[0]
        self.assertRegex(build, r"timeout-minutes: \d+")
        self.assertIn("uses: ./.github/actions/pipeline-build", build)
        # A save from a merge group is invisible to other refs and only takes cache space.
        self.assertIn("save-cache: ${{ github.event_name == 'push' && "
                      "github.ref == 'refs/heads/main' }}\n", build)
        self.assertIn('heavy: "false"', build)

    def test_manual_dispatch_checks_the_dispatched_commit(self):
        # A dispatch (by hand, for debugging) has no merge
        # group or pull request, so the source must fall back to github.sha.
        workflow = Path(".github/workflows/fragment.yml").read_text()
        self.assertIn("workflow_dispatch:", workflow)
        source, = re.findall(r"SOURCE: (.*)", workflow)
        self.assertRegex(source, r"\"workflow_dispatch\"(?:,\"schedule\")?\]'\), github\.event_name\) && github\.sha")

    def test_gate_waits_for_its_own_build_even_on_lane_prs(self):
        gate = Path(".github/workflows/gate.yml").read_text()
        required = gate.split("\n  required:\n")[1].split("runs-on:", 1)[0]
        self.assertRegex(required, r"needs: \[.*\bfragment\b.*\]")
        workflow = Path(".github/workflows/fragment.yml").read_text()
        # A separate push can be rerun or superseded after a successful lookup.
        # Only the build in this Gate run may supply the checked revision.
        self.assertIn("value: ${{ jobs.build.outputs.checked }}", workflow)
        self.assertIn("checked: ${{ steps.complete.outputs.checked }}", workflow)
        self.assertNotIn("verify-push", gate)

    def test_fragment_runs_in_pinned_image_without_runner_installers(self):
        workflow = Path(".github/workflows/fragment.yml").read_text()
        self.assertRegex(workflow, r"(?m)^      image: ghcr\.io/vrai-lang/fragment-ci@sha256:[0-9a-f]{64}$")
        self.assertIn("options: --memory=12g --memory-swap=12g", workflow)
        for command in ("apt-get", "curl ", "elan toolchain install"):
            self.assertNotIn(command, workflow)

    def test_wrong_image_toolchain_stops_before_fragment(self):
        workflow = Path(".github/workflows/fragment.yml").read_text()
        block = workflow.split("        id: complete\n")[1]
        script, = re.findall(r"        run: \|\n((?:          .*\n)+)", block)
        with tempfile.TemporaryDirectory() as tmp:
            pin = Path(tmp) / "lean-toolchain"
            script = textwrap.dedent(script).replace("/opt/fragment/lean-toolchain", str(pin))
            # Use the real revision and pin checks. Only stub the heavy build.
            script = 'just() { echo "$1"; }\n' + script
            source = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
            env = {"PATH": os.environ["PATH"], "HOME": tmp, "SOURCE": source,
                   "GITHUB_WORKSPACE": str(Path.cwd()), "GITHUB_OUTPUT": str(Path(tmp) / "output")}
            expected = Path("formal/Pipeline/lean-toolchain").read_text()
            for value in (expected + ".mismatch", expected):
                pin.write_text(value)
                result = subprocess.run(["bash", "-eo", "pipefail", "-c", script],
                                        env=env, text=True, capture_output=True)
                self.assertEqual(result.returncode == 0, value == expected, result.stderr)
                self.assertEqual("fragment-ci" in result.stdout, value == expected)
                self.assertEqual(Path(env["GITHUB_OUTPUT"]).exists(), value == expected)

    def test_hosted_log_pairs_revision_with_exporter_digest(self):
        recipe = Path("justfile").read_text().split("\nfragment-ci:\n")[1]
        # Exercise the evidence block with a real binary and checksum utility.
        evidence = recipe[recipe.index('sha256sum "$exporter"'):recipe.index('log="$RUNNER_TEMP/fragment.log"')]
        with tempfile.TemporaryDirectory() as tmp:
            exporter = Path(sys.executable)
            digest = sha256(exporter.read_bytes()).hexdigest()
            log = subprocess.check_output(
                ["bash", "-euo", "pipefail", "-c", evidence],
                env={**os.environ, "exporter": str(exporter), "RUNNER_TEMP": tmp, "SOURCE": HEAD},
                text=True)
            self.assertIn(f"source={HEAD} surface_ast_dump SHA256={digest}", log.splitlines())


class LeanBuildLog(unittest.TestCase):
    def check_log(self, log: str) -> subprocess.CompletedProcess[str]:
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "build.log"
            path.write_text(log)
            return subprocess.run([sys.executable, "-B", "ci/lean_axioms.py", str(path)],
                                  capture_output=True, text=True)

    def test_composed_and_interop_count_wrapped_and_flat_reports(self):
        report = "info: 'Example' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        result = self.check_log(report + report.replace(", ", ",\n "))
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(result.stdout, "2 depends on axioms: [propext, Classical.choice, Quot.sound]\n")

    def test_valid_report_cannot_mask_bad_or_incomplete_reports(self):
        valid = "info: 'Good' depends on axioms: [propext]\n"
        for bad in ("[propext,\n unsafeAxiom]", "[propext,\n sorryAx]", "[propext,", "[]"):
            with self.subTest(bad=bad):
                result = self.check_log(valid + f"info: 'Bad' depends on axioms: {bad}\n")
                self.assertNotEqual(result.returncode, 0)
        self.assertNotEqual(self.check_log("Build completed successfully.\n").returncode, 0)
        self.assertNotEqual(self.check_log(valid + "declaration uses 'sorry'\n").returncode, 0)


class Transcript(unittest.TestCase):
    def setUp(self):
        self.exporter = "/work/spock/target/release/examples/surface_ast_dump"
        self.command = ("lake env lean -j1 --run scripts/FragmentTest.lean --experimental-fragment "
                        f"'{self.exporter}' 'complete'")
        self.names = ["Pipeline.Surface.Tr.Fragment.wellFormed_file", "Surface.Check.Ty.beq_iff_eq"]
        self.log = "\n".join([
            "info: 'TypedTLA.type_soundness' depends on axioms: [propext, Quot.sound]",
            self.command,
            f"{self.names[0]}: [propext, Classical.choice, Quot.sound]",
            f"{self.names[1]}: [propext]",
            Path("ci/fragment_expected.txt").read_text(),
        ])

    def test_complete_only(self):
        self.assertEqual(len(fragment.check(self.log, self.exporter, self.names)), 2)
        for bad in (self.log.replace("complete", "controls"), self.log.replace(self.exporter, "old"),
                    self.log.replace(self.command, ""), self.command + "\n" + self.log,
                    "effect threaded accept ok\n" + self.log):
            with self.assertRaises(ValueError):
                fragment.check(bad, self.exporter, self.names)

    def test_trust_and_audit_identity(self):
        for bad in (self.log.replace("propext, Quot.sound", "unsafeAxiom"),
                    self.log.replace("[propext]", "[native_decide]"),
                    self.log.replace(self.names[1], self.names[0]),
                    "declaration uses 'sorry'\n" + self.log, "sorryAx\n" + self.log):
            with self.assertRaises(ValueError):
                fragment.check(bad, self.exporter, self.names)

    def test_wrapped_build_reports_preserve_the_harness_audits(self):
        report = ("info: Composed.lean:1026:0: 'Composed.Examples.ConservativeMutants."
                  "handleShape_conservative' depends on axioms: [propext,\n"
                  " Classical.choice,\n Quot.sound]\n")
        expected = fragment.check(self.log, self.exporter, self.names)
        self.assertEqual(fragment.check(report * 2 + self.log, self.exporter, self.names), expected)
        with self.assertRaises(ValueError):
            fragment.check(self.log.replace("Classical.choice, ", "Classical.choice,\n "),
                           self.exporter, self.names)

    def test_wrapping_cannot_hide_an_axiom_or_consume_another_record(self):
        prefix = "info: 'Example' depends on axioms: [propext,\n"
        for tail, error in (
            (" sorryAx]", "sorry in fragment build"),
            (" unsafeAxiom,\n Quot.sound]", "unexpected axioms"),
            (" Classical.choice,\n native_decide]", "unexpected axioms"),
            (" Classical.choice,", "malformed axiom report"),
            (" Classical.choice", "malformed axiom report"),
            ("\n Quot.sound]", "malformed axiom report"),
            (" Quot.sound] extra", "malformed axiom report"),
            ("rejected depth 17\n Quot.sound]", "malformed axiom report"),
            (" Example.other: [propext]\n Quot.sound]", "malformed axiom report"),
            ("Quot.sound]", "malformed axiom report"),
        ):
            with self.subTest(tail=tail), self.assertRaisesRegex(ValueError, error):
                fragment.check(prefix + tail + "\n" + self.log, self.exporter, self.names)

    def test_changed_controls_even_with_same_count(self):
        for control in ("rejected depth 17", "bounds valid", "same-type E[0]", "bare Some Front.run",
                        "effect threaded accept ok", "effect receiver trFx refused"):
            with self.subTest(control=control), self.assertRaises(ValueError):
                fragment.check(self.log.replace(control, "rejected keyword"), self.exporter, self.names)
        with self.assertRaises(ValueError):
            fragment.check(self.log + "rejected depth 17\n", self.exporter, self.names)
