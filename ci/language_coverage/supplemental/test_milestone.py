"""Offline milestone controls with real validators and a small synthetic selection."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from dataclasses import replace
from functools import partial
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import milestone
import history
import test_grade_evidence
from cases import CASES, HERE
from inventory import inventory, require
from run import digest
from supplemental.test_check import PacketFiles
from validate import ALL, evaluate, read_evidence, unique

sys.path.insert(0, str(HERE / "scope_delta"))
from test_compare import synthetic_hidden

sys.path.insert(0, str(HERE.parent / "language_pairs"))
from first import test_profile_controls
from flag_profiles import check as flag_checks
# The synthetic FLAG2 fixture imports its sibling as "check". Keep that
# binding local to the fixture, away from the frontend's check module.
with patch.dict(sys.modules, check=flag_checks):
    from flag_profiles import test_check as flag_fixtures

SHA = "a" * 40
RUNNER = "12345"
HIDDEN = "setting.hidden"
RANK = "setting.rankings"
UNAVAILABLE = {"evidence": "unavailable"}
GRADES = {"success": "expect.ok", "live": "expect.deadlock", "invariant": "expect.invariant",
          "step": "expect.step_property", "property": "expect.property"}
PROFILES = {"explicit_path": "ExprKind.GenericPath", "inferred_call": "flag.experimental-generic-functions",
            "ghost": "flag.experimental-ghost-carriers"}
FLAGS = {"guard": "flag.experimental-action-guards", "pattern": "flag.experimental-predicate-patterns"}


def grade_packet() -> dict:
    # Reuse the paired collector fixture, including property_ok's later proposal.
    capture = test_grade_evidence.GradeEvidence()
    capture.setUp()
    ordinary = capture.packet["pairs"]["property"]["bad"]["ordinary"]
    ordinary["trace"].append(dict(action="State::jump", args=[], state=dict(n=0)))
    ordinary["back_to"] = 2
    capture.set_property_witness(3, [0, 2, 0], None)
    return capture.packet


def flag_adapter():
    """Stand in only for the separate FLAGJOIN adapter. Check actual FLAG2 envelopes."""
    def validate(stem, text, revision, tools):
        packet = flag_checks.validate_packet(text, revision, tools)
        require(packet["id"] == flag_checks.IDS[stem], "wrong extension")
        return packet

    def observations(stem, packet):
        good, bad = flag_checks.models(stem)
        cases = packet["cases"]
        pair = (milestone.compare.witness(cases[good]), milestone.compare.witness(cases[bad]))
        return [milestone.Observation(flag_checks.IDS[stem], [pair])]

    return SimpleNamespace(
        validate_guard_packet=partial(validate, flag_checks.GUARD),
        validate_pattern_packet=partial(validate, flag_checks.PATTERN),
        guard_observations=partial(observations, flag_checks.GUARD),
        pattern_observations=partial(observations, flag_checks.PATTERN))


class Milestone(PacketFiles):
    @classmethod
    def setUpClass(cls):
        cls.catalog = inventory()
        cls.registry = CASES | {HIDDEN: ALL[HIDDEN]}
        cls.data = read_evidence()
        inputs = ("cases.py", "run.py", "expansion.py", "catalog.tsv", "sources.sha256", "justfile")
        cls.data.update(revision=SHA, run="f" * 32, harness={k: digest(HERE / k) for k in inputs},
                        measurement=dict(runner=RUNNER, wall_seconds=1, peak_child_kib=128))
        cls.data["cases"][HIDDEN] = synthetic_hidden()
        # The raw trace and trace_controls fixtures share model names but have
        # distinct sources. The synthetic capture normally hashes only the name.
        for case, (entry, model) in zip(cls.data["cases"][HIDDEN], ALL[HIDDEN], strict=True):
            request = sha256(f"{entry}\0{model}".encode()).hexdigest()
            case["attempts"][0]["request"] = case["answer"][1]["result"]["receipt"]["request"] = request
        outcomes = evaluate(cls.data, SHA, list(cls.registry))
        prior = history.previous()
        changes = history.comparison(prior["statuses"], history.catalog_statuses(cls.catalog, outcomes))
        cls.summary = dict(revision=SHA, run=cls.data["run"], full=True, diagnostic=True,
                           selected=list(cls.registry), results=outcomes, comparison=changes,
                           cost=cls.data["measurement"], reviewed_reference=prior["review"])
        cls.exports = dict(grade=grade_packet(),
                           profile=json.loads(test_profile_controls.ProfileControls().simulate(revision=SHA)),
                           guard=flag_fixtures.example(flag_checks.GUARD),
                           pattern=flag_fixtures.example(flag_checks.PATTERN))

    def setUp(self):
        super().setUp()
        self.raw = self.home / "raw.json"
        self.sidecar = self.home / "summary.json"
        self.write_artifact(self.data, self.summary)
        # Only shrink the comparator's required selection. The live CLI must
        # reject this same artifact, even with full=true and a matching hash.
        self.enterContext(patch.object(milestone.compare, "ALL", self.registry))
        for kind, digit in zip(self.exports, "cd12", strict=True):
            self.packets[kind] = deepcopy(self.exports[kind])
            self.pins[kind] = dict(tools=self.packets[kind]["tools"])
            self.repin(kind, revision=SHA, run=digit * 32)

    def write_artifact(self, data, summary):
        self.raw.write_text(json.dumps(data))
        self.sidecar.write_text(json.dumps(dict(summary, sha256=digest(self.raw))))

    def repin(self, kind, **changes):
        self.packets[kind].update(changes)
        self.pins[kind].update(changes)
        self.save(kind)

    def report(self, *kinds):
        return milestone.report(self.home, SHA, RUNNER, {kind: self.paths(kind) for kind in kinds})

    def run_cli(self, *kinds):
        argv = [milestone.__file__, str(self.home), SHA, RUNNER]
        for kind in kinds:
            argv.extend(["--" + kind, *map(str, self.paths(kind))])
        with patch.object(sys, "argv", argv):
            milestone.main()

    def cli(self, *kinds):
        output = StringIO()
        with redirect_stdout(output):
            self.run_cli(*kinds)
        return json.loads(output.getvalue(), object_pairs_hook=unique)

    def transplant_request(self, kind, request, other):
        # Keep receipts, attempts and producer-specific copies in sync, then re-pin the bytes.
        self.assertNotEqual(request, other)
        self.packets[kind] = json.loads(json.dumps(self.packets[kind]).replace(request, other))
        self.save(kind)

    def reject_reuse(self, *kinds):
        for order in dict.fromkeys((kinds, kinds[::-1])):
            with self.subTest(order=order), self.assertRaisesRegex(ValueError, "reused request"):
                self.report(*order)
        out, error = StringIO(), StringIO()
        with redirect_stdout(out), redirect_stderr(error), self.assertRaises(SystemExit) as failure:
            self.run_cli(*kinds)
        self.assertEqual((failure.exception.code, out.getvalue()), (2, ""))
        self.assertIn("reused request", error.getvalue())

    def test_catalog_once_even_without_supplements(self):
        report = self.report()
        rows = report["rows"]
        expected = {k for k, (area, _, _) in self.catalog.items() if area != "Excluded"}
        self.assertEqual(rows.keys(), expected)
        self.assertEqual(len(rows), 455)
        self.assertNotIn("setting.expect", rows)
        self.assertNotIn("expect.assumption", rows)
        self.assertEqual(report["outside_catalog"]["expect.assumption"], "unavailable")
        self.assertEqual(report["raw_selected"], len(self.registry))
        self.assertEqual(report["tools"], self.data["tools"])
        self.assertEqual(report["sha256"], digest(self.raw))
        self.assertEqual(report["raw_comparison"], self.summary["comparison"])
        self.assertEqual(report["raw_totals"]["raw"]["checked"], 4)
        self.assertEqual(report["raw_totals"]["semantic_checked"], 3)
        self.assertEqual(report["pending_registrations"]["candidates"], {})
        self.assertTrue(all(row["supplemental"] == UNAVAILABLE for row in rows.values()))
        self.assertEqual(rows["expect.ok"]["duty"], "grade")
        self.assertEqual(rows["expect.ok"]["raw"], "untested")
        self.assertEqual(rows["expect.ok"]["pair"], [])
        unsupported = rows["constraint.edge"]
        self.assertEqual(unsupported["raw"], "unsupported")
        self.assertFalse(unsupported["semantic_checked"])
        self.assertEqual(unsupported["pair"][1]["engine"], "no certificate")
        self.assertIsNone(unsupported["pair"][1]["request"])
        print(f"Inventory only: {len(rows)} non-excluded IDs, {len(ALL)} live registrations. "
              f"Synthetic selection: {len(self.registry)}.")

    def test_current_pairs_and_ordering_controls_leave_raw_scope_intact(self):
        self.repin("rank", revision=SHA)
        report = self.cli("rank", "trace")
        raw = self.report()
        for field in ("raw_selected", "raw_totals", "groups", "areas", "raw_comparison"):
            self.assertEqual(report[field], raw[field])
        self.assertIs(report["diagnostic"], True)
        self.assertEqual(report["historical"], {})
        for kind in ("trace", "rank"):
            self.assertEqual(report["current"][kind]["recorded"], self.pins[kind])
        rows = report["rows"]
        self.assertEqual(report["pending_registrations"], dict(owner="#1829", candidates={
            "setting.inputs": "declaration only", "setting.environment": "declaration only",
            "setting.log": "declaration only", RANK: "projected ranking only"}))
        self.assertEqual(rows[HIDDEN]["raw"], "checked")
        self.assertFalse(rows[HIDDEN]["semantic_checked"])
        self.assertEqual(rows[HIDDEN]["pair"], raw["rows"][HIDDEN]["pair"])
        self.assertEqual(rows[HIDDEN]["supplemental"]["evidence"], "declaration only")
        inputs = rows["setting.inputs"]
        self.assertEqual(inputs["raw"], "untested")
        self.assertFalse(inputs["semantic_checked"])
        self.assertEqual(inputs["pair"], [])
        good, bad = inputs["supplemental"]["pairs"][0]
        self.assertEqual([good["model"], bad["model"]], ["inputs_ok", "inputs_bad"])
        self.assertEqual([good["engine"], bad["engine"]], ["induction", "finite"])
        self.assertEqual(good["profile"], self.packets["trace"]["cases"]["inputs_ok"]["answer"][1]["profile"])
        self.assertEqual(good["lowering"], {"default": None, "gate": None})
        self.assertEqual(inputs["supplemental"]["controls"][0]["model"], "ordered_inputs")
        self.assertEqual(rows["setting.log"]["supplemental"]["pairs"][1][0]["trace"]["log"]["names"],
                         ["reverse"])
        ranks = rows[RANK]["supplemental"]
        self.assertEqual(ranks["evidence"], "projected ranking only")
        decrease, constant = ranks["pairs"][0]
        self.assertEqual(decrease["projected_rank"]["statement"], "RankingStatementV11.Eventually.Certified")
        self.assertEqual(constant["projected_rank"]["statement"], "RankingStatementV11.Eventually.Failed")
        self.assertEqual(constant["verdict"], "verified-projected")
        self.assertEqual(constant["ordinary"], {"kind": "ok"})
        self.assertEqual(constant["scope"]["omitted"], [["fairness", 3], ["properties", 4], ["rankings", 5]])
        retry = rows["chance.retry"]
        self.assertEqual(retry["raw"], "partial")
        self.assertFalse(retry["semantic_checked"])
        self.assertIn("expect@4", retry["reason"])
        self.assertEqual(retry["pair"][1]["scope"]["omitted"], [["expect", 4]])

    def test_six_collections_explain_only_fifteen_ids_without_changing_raw_evidence(self):
        self.repin("rank", revision=SHA)
        raw = self.cli()
        # Exercise the real adapter on an integrated checkout. Standalone
        # wiring still exercises both FLAG2 validators and the full CLI.
        if not Path(milestone.__file__).with_name("flag_adapter.py").is_file():
            self.enterContext(patch.dict(sys.modules, {"supplemental.flag_adapter": flag_adapter()}))
        report = self.cli(*self.packets)
        for field in ("raw_selected", "raw_totals", "raw_comparison", "groups", "areas"):
            self.assertEqual(report[field], raw[field])
        self.assertEqual(report["current"].keys(), self.packets.keys())
        for kind, record in report["current"].items():
            self.assertEqual(record["recorded"], self.pins[kind])
        rows = report["rows"]
        expected = {HIDDEN, "setting.inputs", "setting.environment", "setting.log", RANK,
                    *GRADES.values(), *PROFILES.values(), *FLAGS.values()}
        self.assertEqual(len(report["current"]), 6)
        self.assertEqual(len(expected), 15)
        self.assertCountEqual([key for record in report["current"].values() for key in record["ids"]], expected)
        self.assertEqual({k for k, v in rows.items() if v["supplemental"] != UNAVAILABLE}, expected)
        self.assertEqual(report["pending_registrations"]["candidates"].keys(), expected - {HIDDEN})
        self.assertEqual(rows["chance.retry"]["raw"], "partial")
        self.assertEqual(len(rows), 455)
        for key, row in rows.items():
            self.assertEqual(row | {"supplemental": UNAVAILABLE}, raw["rows"][key])
        for kind, key in FLAGS.items():
            observation = rows[key]["supplemental"]
            self.assertEqual(observation["producer"], kind)
            self.assertEqual(observation["evidence"], "opt-in only")
            self.assertEqual([s["model"] for s in observation["pairs"][0]],
                             list(self.packets[kind]["cases"]))
        print("Synthetic join: 455 IDs, 15 supplemental, 14 pending, 0 raw changes.")

    def test_grade_cannot_reuse_generic_path_request_in_either_order(self):
        request = self.packets["grade"]["pairs"]["success"]["ok"]["test_grade"]["request"]
        other = self.report("profile")["rows"]["ExprKind.GenericPath"]["supplemental"]["pairs"][0][0]["request"]
        self.transplant_request("grade", request, other)
        side = self.report("grade")["rows"]["expect.ok"]["supplemental"]["pairs"][0][0]
        self.assertEqual(side["request"], other)
        self.reject_reuse("grade", "profile")

    def test_hidden_cannot_reuse_a_raw_request_even_on_another_row(self):
        rows = self.report()["rows"]
        for key, model, side in ((HIDDEN, "hidden_ok", 0), ("chance.retry", "hidden_bad", 1)):
            with self.subTest(key=key, model=model), patch.dict(self.packets):
                request = self.packets["trace"]["groups"]["hidden"]["requests"][model]
                self.transplant_request("trace", request, rows[key]["pair"][side]["request"])
                self.reject_reuse("trace")

    def test_ordered_trace_control_cannot_reuse_a_current_ranking_request_in_either_order(self):
        request = self.packets["trace"]["groups"]["inputs"]["requests"]["ordered_inputs"]
        other = self.packets["rank"]["cases"]["decreasing"]["attempts"][0]["request"]
        self.transplant_request("trace", request, other)
        # Historical rankings are indexed, but their witnesses are not displayed.
        for order in (("trace", "rank"), ("rank", "trace")):
            report = self.report(*order)
            self.assertIn("rank", report["historical"])
            self.assertEqual(report["rows"][RANK]["supplemental"], UNAVAILABLE)
            self.assertEqual(report["rows"]["setting.inputs"]["supplemental"]["controls"][0]["request"], other)
        self.repin("rank", revision=SHA)
        self.reject_reuse("trace", "rank")

    def test_grade_sides_are_ordered_by_model_and_preserve_the_selected_audits(self):
        rows = self.cli("grade")["rows"]
        for stem, key in GRADES.items():
            observed = rows[key]["supplemental"]
            self.assertEqual(observed["evidence"], "grade only")
            pair = self.packets["grade"]["pairs"][stem]
            good, bad = observed["pairs"][0]
            for name, side in (("ok", good), ("bad", bad)):
                case = pair[name]
                self.assertEqual((side["entry"], side["model"], side["side"]),
                                 (pair["source"], f"{stem}_{name}", name))
                self.assertEqual(side["ordinary"], case["ordinary"]["outcome"])
                self.assertEqual(side["result"], case["raw"]["result"])
                self.assertNotIn("lowering", side)
                for field in ("raw_attempt", "attempt", "test_grade"):
                    self.assertEqual(side[field], case[field])
                matched = (stem == "success") == (name == "ok")
                self.assertIs(side["test_grade"]["grade"]["matched"], matched)
                code = int(name == "bad")
                self.assertEqual((side["ordinary_exit"], side["raw_exit"], side["graded_exit"]),
                                 (int(not matched), code, code))
        good, bad = rows["expect.property"]["supplemental"]["pairs"][0]
        self.assertEqual((good["attempt"]["route"], bad["attempt"]["route"]), ("whole", "lasso"))
        self.assertEqual(bad["result"]["temporal"]["lasso"],
                         dict(states=[{"n": 0}, {"n": 2}, {"n": 0}], back=None))

    def test_profile_labels_preserve_both_lowerings_and_six_distinct_requests(self):
        rows = self.cli("profile")["rows"]
        requests = set()
        for stem, key in PROFILES.items():
            observed = rows[key]["supplemental"]
            self.assertEqual(observed["evidence"], "opt-in only")
            for suffix, side in zip(("ok", "bad"), observed["pairs"][0], strict=True):
                model = f"{stem}_{suffix}"
                self.assertEqual(side["model"], model)
                case = self.packets["profile"]["cases"][model]
                self.assertEqual(side["profile"], case["answer"][1]["profile"])
                self.assertEqual(side["lowering"], dict(default=case["lowered"][0], gate=None))
                self.assertTrue(side["lowering"]["default"])
                requests.add(side["request"])
        self.assertEqual(len(requests), 6)

    def test_mixed_revisions_index_only_validated_historical_ids(self):
        for kind in ("grade", "profile", "guard"):
            self.repin(kind, revision="e" * 40)
        with patch.dict(sys.modules, {"supplemental.flag_adapter": flag_adapter()}):
            report = self.cli("grade", "profile", "guard", "pattern")
        self.assertEqual(report["current"].keys(), {"pattern"})
        self.assertEqual(report["pending_registrations"]["candidates"].keys(), {FLAGS["pattern"]})
        for kind, ids in (("grade", GRADES.values()), ("profile", PROFILES.values()), ("guard", [FLAGS["guard"]])):
            self.assertEqual(report["historical"][kind], dict(recorded=self.pins[kind], ids=sorted(ids)))
            for key in ids:
                self.assertEqual(report["rows"][key]["supplemental"], UNAVAILABLE)
        self.packets["grade"]["pairs"]["property"]["ok"]["attempt"]["route"] = "proposed"
        self.save("grade")
        with self.assertRaisesRegex(ValueError, "stale graded audit"):
            self.report("grade")

    def test_single_settings_export_cannot_smuggle_an_extra_ordinary_claim(self):
        self.repin("rank", revision=SHA)
        for kind, model in (("trace", "log_ok"), ("rank", "decreasing")):
            self.packets[kind]["cases"][model]["stock"][1]["conformance"] = True
            self.save(kind)
            with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "unexpected ordinary field"):
                self.report(kind)

    def test_grade_rejects_swapped_sides_missing_side_changed_occurrence_and_zero_audit(self):
        for mutation in ("swap", "missing", "occurrence", "boolean", "audit"):
            packet = self.packets["grade"] = deepcopy(self.exports["grade"])
            pair = packet["pairs"]["property"]
            bad = pair["bad"]
            if mutation == "swap":
                pair["ok"], pair["bad"] = bad, pair["ok"]
            elif mutation == "missing":
                del pair["bad"]
            elif mutation == "audit":
                bad["graded_attempts"][-1]["audit"]["processes"] = bad["attempt"]["audit"]["processes"] = 0
            else:
                for proof in (bad["test_grade"], bad["graded"]["test_grade"]):
                    proof["grade"]["occurrence"]["index"] = False if mutation == "boolean" else 1
            self.repin("grade", run="c" * 32)
            with self.subTest(change=mutation), redirect_stderr(StringIO()), self.assertRaises(ValueError):
                self.report("grade")

    def test_profile_rejects_relabelled_model_wrong_profile_default_acceptance_and_zero_audit(self):
        for mutation in ("label", "profile", "default", "audit", "request"):
            packet = self.packets["profile"] = deepcopy(self.exports["profile"])
            cases = packet["cases"]
            case = cases["ghost_ok"]
            if mutation == "label":
                cases["ghost_ok"], cases["inferred_call_ok"] = cases["inferred_call_ok"], case
            elif mutation == "profile":
                case["answer"][1]["profile"] = ["experimental-action-guards"]
            elif mutation == "default":
                case["lowered"][0] = None
            elif mutation == "audit":
                case["attempts"][-1]["audit"] = 0
            else:
                request = cases["explicit_path_ok"]["attempts"][-1]["request"]
                case["attempts"][-1]["request"] = case["answer"][1]["result"]["receipt"]["request"] = request
            self.repin("profile", run="d" * 32)
            with self.subTest(change=mutation), self.assertRaises(ValueError):
                self.report("profile")

    def test_new_collections_require_distinct_runs_and_independent_pins(self):
        with patch.dict(sys.modules, {"supplemental.flag_adapter": flag_adapter()}):
            for kind, other in (("grade", "profile"), ("profile", "grade"),
                                ("guard", "pattern"), ("pattern", "guard")):
                with self.subTest(kind=kind, swap=other), self.assertRaises(ValueError):
                    milestone.report(self.home, SHA, RUNNER, {kind: self.paths(other)})
                packet, pins = self.paths(kind)
                missing = dict(self.pins[kind])
                del missing["tools"]
                pins.write_text(json.dumps(missing))
                with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "expected revision"):
                    self.report(kind)
                self.save(kind)
                packet.write_bytes(packet.read_bytes() + b" ")
                with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "wrong raw digest"):
                    self.report(kind)
                original = self.pins[kind]["run"]
                self.repin(kind, run=self.pins[other]["run"])
                with self.subTest(kind=kind), self.assertRaisesRegex(ValueError, "reused collection run"):
                    self.report(other, kind)
                self.repin(kind, run=original)

    def test_flags_require_four_distinct_requests_even_across_revisions(self):
        request = self.packets["guard"]["cases"]["guard_match_ok"]["attempts"][-1]["request"]
        case = self.packets["pattern"]["cases"]["pattern_bad"]
        result = case["answer"][1]["result"]
        case["attempts"][-1]["request"] = result["receipt"]["request"] = result["temporal"]["request"] = request
        self.repin("pattern", revision="e" * 40)
        with patch.dict(sys.modules, {"supplemental.flag_adapter": flag_adapter()}):
            self.assertIn("pattern", self.report("pattern")["historical"])
            with self.assertRaisesRegex(ValueError, "reused request across flag profiles"):
                self.report("guard", "pattern")

    def test_missing_flag_adapter_is_fatal_only_when_requested(self):
        with patch.dict(sys.modules, {"supplemental.flag_adapter": None}):
            self.assertEqual(self.cli("grade", "profile")["current"].keys(), {"grade", "profile"})
            for kind in FLAGS:
                error = StringIO()
                with self.subTest(kind=kind), redirect_stderr(error), self.assertRaises(SystemExit) as failure:
                    self.cli(kind)
                self.assertEqual(failure.exception.code, 2)
                self.assertIn(f"--{kind} requires supplemental.flag_adapter", error.getvalue())

    def test_cross_revision_is_validated_but_never_joined(self):
        report = self.report("trace", "rank")
        self.assertEqual(report["current"].keys(), {"trace"})
        self.assertEqual(report["historical"], {"rank": dict(recorded=self.pins["rank"], ids=[RANK])})
        self.assertEqual(report["rows"][RANK]["supplemental"], UNAVAILABLE)
        self.assertNotIn(RANK, report["pending_registrations"]["candidates"])
        self.packets["rank"]["cases"]["constant_rank"]["attempts"][0]["audit"] = 0
        self.save("rank")
        with self.assertRaisesRegex(ValueError, "audit mismatch"):
            self.report("trace", "rank")

    def test_reused_run_across_supplements_or_hosted_collection(self):
        for run in (self.pins["trace"]["run"], self.data["run"]):
            self.repin("rank", revision=SHA, run=run)
            with self.subTest(run=run), self.assertRaisesRegex(ValueError, "reused collection run"):
                self.report("rank", "trace")

    def test_independent_pins_and_rehashed_duplicate_packet_key(self):
        packet, pins = self.paths("trace")
        for field in ("sha256", "revision", "tools", "run"):
            pins.write_text(json.dumps(self.pins["trace"] | {field: self.pins["rank"][field]}))
            with self.subTest(field=field), self.assertRaises(ValueError):
                self.report("trace")
        packet.write_text(packet.read_text().replace('"audit":', '"audit": 0, "audit":', 1))
        pins.write_text(json.dumps(dict(self.pins["trace"], sha256=digest(packet))))
        with self.assertRaisesRegex(ValueError, "duplicate evidence key"):
            self.report("trace")

    def test_stale_sha_and_wrong_runner_even_with_consistent_files(self):
        for sha, runner, reason in (("c" * 40, RUNNER, "revision"), (SHA, "444", "runner")):
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                milestone.report(self.home, sha, runner, {})
        for runner in ("local", "0", "001"):
            measurement = dict(self.data["measurement"], runner=runner)
            self.write_artifact(dict(self.data, measurement=measurement), dict(self.summary, cost=measurement))
            with self.subTest(runner=runner), self.assertRaisesRegex(ValueError, "runner"):
                milestone.report(self.home, SHA, runner, {})

    def test_duplicate_hosted_fields_and_missing_raw_pair(self):
        for path in (self.raw, self.sidecar):
            original = path.read_text()
            path.write_text('{"revision":"stale",' + original[1:])
            with self.subTest(file=path.name), self.assertRaisesRegex(ValueError, "duplicate evidence key"):
                self.report("trace")
            path.write_text(original)
        data = deepcopy(self.data)
        del data["cases"][HIDDEN]
        self.write_artifact(data, self.summary)
        with self.assertRaisesRegex(ValueError, "full diagnostic selection"):
            self.report("trace")

    def test_summary_cannot_promote_unsupported_or_partial_pairs(self):
        for key in ("constraint.edge", "chance.retry"):
            results = self.summary["results"] | {key: ["checked", "Both duties answered."]}
            self.write_artifact(self.data, dict(self.summary, results=results))
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "inconsistent results"):
                self.report("trace", "rank")

    def test_adapter_cannot_duplicate_an_id_or_assign_a_grade_to_retry(self):
        # A valid packet does not license its display adapter to bind a
        # different duty, repeat a key or introduce an excluded catalog ID.
        producer = milestone.PRODUCERS["trace"]
        for key, duty, error in ((HIDDEN, "declaration", "duplicate supplemental ID"),
                                 ("setting.expect", "grade", "unexpected supplemental ID"),
                                 ("chance.retry", "grade", "unexpected supplemental ID")):
            def misbound(packet):
                row = next(iter(producer.observations(packet)))
                return [replace(row, key=key)] * 2

            altered = replace(producer, duty=duty, observations=misbound)
            with self.subTest(key=key), patch.dict(milestone.PRODUCERS, trace=altered):
                with self.assertRaisesRegex(ValueError, error):
                    self.report("trace")

    def test_cli_refuses_partial_registry_and_repeated_packet_flags_without_output(self):
        trace = ["--trace", *self.paths("trace")]
        options_and_errors = [(trace, "full diagnostic selection")]
        for kind in self.packets:
            options_and_errors.append((["--" + kind, *self.paths(kind)] * 2, "duplicate --" + kind))
        for options, error in options_and_errors:
            proc = subprocess.run([sys.executable, "-B", milestone.__file__, self.home, SHA, RUNNER, *options],
                                  text=True, capture_output=True)
            self.assertEqual((proc.returncode, proc.stdout), (2, ""))
            self.assertIn(error, proc.stderr)

    def test_optimized_cli_refuses_before_reading_any_evidence(self):
        args = [arg for kind in self.packets for arg in ("--" + kind, *self.paths(kind))]
        for flags, env in [(("-O",), None), (("-OO",), None), ((), dict(os.environ, PYTHONOPTIMIZE="2"))]:
            proc = subprocess.run([sys.executable, "-B", *flags, milestone.__file__, self.home, SHA, RUNNER,
                                   *args], env=env, text=True, capture_output=True)
            self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                             (1, "", "corpus checks require assertions\n"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
