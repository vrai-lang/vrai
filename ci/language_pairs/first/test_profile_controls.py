"""Exercise the live collector with synthetic dumper and CLI replies only."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

from cases import BIN, DUMPS, FLAGS
from expansion import fixture
from profile_controls import check, controls, validate_packet
import profile_evidence
import run
from validate import CORPUS, envelope

TOOLS = {tool: sha256(tool.encode()).hexdigest() for tool in [BIN, *DUMPS]}
PINNED_TOOLS = TOOLS | {"lean": sha256(b"lean").hexdigest()}
REVISION = "ab" * 20
LINKER_WARNING = "ld64.lld: warning: directory not found\n"


def example(stem="ghost", broken=True):
    entry = fixture("first/" + stem)
    model = stem + ("_bad" if broken else "_ok")
    generic = stem != "ghost"
    refusal = "unsupported generic functions" if generic else "unsupported ghost fields"
    states = [{"n": 0}, {"n": 2}] if generic else [{"n": 0, "#seen": 0}, {"n": 2, "#seen": 2}]
    stock = dict(outcome=dict(kind="ok"), unchecked=[], trace=[])
    statement = "ComposeStatementV11.Claim" if generic else "SourceStatementV11.Claim"
    request = sha256(model.encode()).hexdigest()
    receipt = dict(statement=statement, request=request)
    result = dict(engine="finite", semantics="v1.1", status="verified-full", receipt=receipt)
    if generic:
        instance = (dict(function="first", name="first<Int, Bool>") if stem == "inferred_call"
                    else dict(function="identity", name="identity<Int>"))
        result["generics"] = dict(copies=[instance], idle=[])
    route = "whole"
    if broken:
        stock.update(outcome=dict(kind="invariant", name="State::safe"),
                     trace=[dict(action=None, args=[], state=states[0]),
                            dict(action="State::jump", args=[], state=states[1])])
        result.update(status="refuted", failure=dict(predicateFalse=dict(slot=0)), states=2,
                      scope=dict(omitted=[], constraints=[], pending=[]))
        route = "spansC" if generic else "spans"
    record = dict(result=result, model=model, profile=CORPUS["PROFILE"], unsigned=True, experimental=True)
    final = dict(model=model, request=request, statement=statement, status=result["status"],
                 reason="-", route=route, audit=1, replay=1)
    return dict(command=[BIN, "check", entry, "--model", model], files={entry: run.digest(entry)},
                lowered=[refusal, None], stock=[int(broken), stock], answer=[int(broken), record], attempts=[final])


class ProfileControls(unittest.TestCase):
    def simulate(self, change_graph=None, reuse=(), revision=None, *, cold=False, checker_stderr=""):
        audited = set()
        refusals = set()
        checker = CORPUS["check"]
        unlinked = set(checker.DISCOVERY) if cold else set()

        def link(lean, lib, name):
            if name in unlinked:
                unlinked.remove(name)
                sys.stderr.write(LINKER_WARNING)

        def reply(command):
            tool, entry = command[:2] if command[0] in DUMPS else (command[0], command[2])
            stem = Path(entry).stem
            if tool in DUMPS:
                models = [stem + "_ok", stem + "_bad"]
                if stem in ("guard_match", "pattern"):
                    reason = ("unsupported action match guards" if stem == "guard_match"
                              else "unsupported predicate patterns")
                    refusals.add((stem, tool))
                else:
                    reason = example(stem)["lowered"][DUMPS.index(tool)]
                graph = dict(entry=entry, models=models, files=[dict(path=entry)],
                             lowered=dict.fromkeys(models, reason))
                if change_graph:
                    change_graph(tool, stem, graph)
                return [0, graph]
            model = command[4]
            case = example(stem, model.endswith("_bad"))
            if command == case["command"] + ["--json", "--no-cache"]:
                return case["stock"]
            self.assertEqual(command, case["command"] + FLAGS)
            log = Path(os.environ["SPOCK_SOURCE_COSTS"])
            self.assertEqual(log.read_text(), "")
            final, = case["attempts"]
            if model in reuse:
                final["request"] = case["answer"][1]["result"]["receipt"]["request"] = "a" * 64
            log.write_text(json.dumps(dict(final, audit=dict(processes=1), replay=dict(processes=1))) + "\n")
            audited.add(model)
            return case["answer"]

        def execute(command, **kwargs):
            code, record = reply(command)
            # Any remaining cold links happen inside the first certificate process.
            stderr = (LINKER_WARNING * len(unlinked) + checker_stderr) if command[-len(FLAGS):] == FLAGS else ""
            return subprocess.CompletedProcess(command, code, json.dumps(record), stderr)

        digest = run.digest
        output, diagnostics = StringIO(), StringIO()
        with (patch.object(subprocess, "run", execute),
              patch.object(checker, "compiler", return_value=Path("lean")),
              patch.object(checker, "library", return_value=Path("lib")),
              patch.object(checker, "writer", link),
              patch.object(run, "digest", lambda p: PINNED_TOOLS[str(p)] if str(p) in PINNED_TOOLS else digest(p)),
              patch.dict(os.environ), redirect_stdout(output), redirect_stderr(diagnostics)):
            if revision is None:
                os.environ.pop("PROFILE_CONTROLS_JSON", None)
            else:
                os.environ["PROFILE_CONTROLS_JSON"] = revision
            try:
                controls()
            except Exception:
                self.assertEqual(output.getvalue(), "", "published incomplete evidence")
                raise
        self.assertEqual(audited, {"inferred_call_ok", "inferred_call_bad", "explicit_path_ok",
                                   "explicit_path_bad", "ghost_ok", "ghost_bad"})
        self.assertEqual(refusals, {(stem, tool) for stem in ("guard_match", "pattern") for tool in DUMPS})
        if cold:
            self.assertIn(LINKER_WARNING, diagnostics.getvalue())
        return output.getvalue()

    def test_cold_link_diagnostics_stay_visible_and_checker_stderr_still_aborts(self):
        for revision in (None, REVISION):
            with self.subTest(revision=revision):
                try:
                    raw = self.simulate(revision=revision, cold=True)
                except ValueError as error:
                    self.fail(f"build diagnostics contaminated the first checker response: {error}")
                self.assertEqual(len(json.loads(raw)["cases"]), 6)
                with self.assertRaisesRegex(ValueError, "ld64.lld"):
                    self.simulate(revision=revision, cold=True, checker_stderr=LINKER_WARNING)

    def test_all_pairs_and_refusals(self):
        text = self.simulate()
        self.assertTrue(text.startswith("{"), "expected a single JSON packet on stdout")
        packet = json.loads(text)
        self.assertEqual(packet.keys(), {"diagnostic", "tools", "profiles", "flags", "ordinary", "cases", "refusals"})
        self.assertEqual(packet["tools"], TOOLS)
        self.assertEqual(packet["profiles"], DUMPS)
        self.assertEqual(packet["flags"], FLAGS)
        self.assertEqual(packet["ordinary"], ["--json", "--no-cache"])
        self.assertEqual(packet["cases"], {
            case["command"][-1]: case
            for stem in ("inferred_call", "explicit_path", "ghost")
            for case in (example(stem, False), example(stem, True))
        })
        self.assertEqual(set(packet["refusals"]), {"guard_match", "pattern"})
        self.assertEqual(validate_packet(text, TOOLS), packet)

    def test_export_pins_revision_tools_and_all_five_source_graphs(self):
        first = json.loads(self.simulate(revision=REVISION))
        second = json.loads(self.simulate(revision=REVISION))
        self.assertEqual(first.get("revision"), REVISION)
        self.assertRegex(first["run"], r"^[0-9a-f]{32}$")
        self.assertNotEqual(first["run"], second["run"])
        self.assertEqual(first["tools"], PINNED_TOOLS)
        self.assertEqual(first["profiles"], DUMPS)
        entries = [fixture("first/" + stem)
                   for stem in ("inferred_call", "explicit_path", "ghost", "guard_match", "pattern")]
        self.assertEqual(first["source"], {p: {p: sha256(Path(p).read_bytes()).hexdigest()} for p in entries})
        self.assertEqual(first["cases"], json.loads(self.simulate())["cases"])

    def test_invalid_export_revision_publishes_nothing(self):
        for revision in ("", "a" * 39, "X" * 40, "0" * 40, REVISION + "\n"):
            with self.subTest(revision=revision), self.assertRaisesRegex(ValueError, "revision"):
                self.simulate(revision=revision)

    def test_display_consumes_one_run_without_admitting_any_matrix_case(self):
        raw = self.simulate(revision=REVISION).encode()
        packet = json.loads(raw)
        pins = dict(revision=REVISION, tools=PINNED_TOOLS, run=packet["run"], sha256=sha256(raw).hexdigest())
        seen = set()
        rows = profile_evidence.observations(raw, pins, seen_runs=seen)
        labels = {"ExprKind.GenericPath": "explicit_path",
                  "flag.experimental-generic-functions": "inferred_call",
                  "flag.experimental-ghost-carriers": "ghost"}
        self.assertEqual(rows.keys(), labels.keys())
        for label, stem in labels.items():
            cases = {name: packet["cases"][name] for name in (stem + "_ok", stem + "_bad")}
            self.assertEqual(rows[label], dict(evidence="opt-in only", cases=cases))
            for name, case in cases.items():
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "default profile rejected"):
                    envelope(case, fixture("first/" + stem), name)
        self.assertEqual(seen, {pins["run"]})
        with self.assertRaisesRegex(ValueError, "duplicate collection run"):
            profile_evidence.observations(raw, pins, seen_runs=seen)

    def test_external_pins_cover_exact_stdout_and_rejected_runs_remain_unused(self):
        raw = self.simulate(revision=REVISION).encode()
        pins = dict(revision=REVISION, tools=PINNED_TOOLS, run=json.loads(raw)["run"], sha256=sha256(raw).hexdigest())
        seen = set()
        for field, other in (("run", "b" * 32), ("revision", "b" * 40), ("revision", None),
                             ("tools", PINNED_TOOLS | {"lean": "c" * 64}), ("sha256", "d" * 64)):
            with self.subTest(field=field), self.assertRaises(ValueError):
                profile_evidence.observations(raw, pins | {field: other}, seen_runs=seen)
        with self.assertRaisesRegex(ValueError, "raw digest"):
            profile_evidence.observations(raw.rstrip(), pins, seen_runs=seen)
        self.assertFalse(seen)

    def test_pinned_reader_requires_complete_unambiguous_provenance(self):
        text = self.simulate(revision=REVISION)
        validate = profile_evidence.validate_packet
        self.assertEqual(validate(text, REVISION, PINNED_TOOLS), json.loads(text))
        with self.assertRaises(ValueError):
            validate(self.simulate(), None, TOOLS)
        with self.assertRaises(ValueError):
            validate(self.simulate(), REVISION, PINNED_TOOLS)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            validate('{"run":"stale",' + text[1:], REVISION, PINNED_TOOLS)
        for field in ("revision", "run", "tools", "profiles", "source"):
            packet = json.loads(text)
            del packet[field]
            with self.subTest(missing=field), self.assertRaises(ValueError):
                validate(json.dumps(packet), REVISION, PINNED_TOOLS)
        for field, value in (("revision", "cd" * 20), ("revision", False), ("run", False), ("run", "0" * 32),
                             ("run", "a" * 31), ("run", "g" * 32), ("profiles", DUMPS[::-1])):
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                validate(json.dumps(json.loads(text) | {field: value}), REVISION, PINNED_TOOLS)
        for tools in (TOOLS, PINNED_TOOLS | {"extra": "1" * 64}, PINNED_TOOLS | {"lean": True},
                      PINNED_TOOLS | {BIN: "1" * 63}):
            with self.subTest(tools=tools), self.assertRaisesRegex(ValueError, "tool digests"):
                validate(json.dumps(json.loads(text) | {"tools": tools}), REVISION, tools)
        for tool in PINNED_TOOLS:
            packet = json.loads(text)
            packet["tools"][tool] = "a" * 64
            with self.subTest(changed=tool), self.assertRaisesRegex(ValueError, "tool digests"):
                validate(json.dumps(packet), REVISION, PINNED_TOOLS)
        for entry in json.loads(text)["source"]:
            packet = json.loads(text)
            packet["source"][entry][entry] = "f" * 64
            with self.subTest(changed=entry), self.assertRaisesRegex(ValueError, "source graph"):
                validate(json.dumps(packet), REVISION, PINNED_TOOLS)

    def test_pinned_reader_rejects_changed_cases_even_with_matching_raw_hash(self):
        text = self.simulate(revision=REVISION)

        def reuse_request(cases):
            request = cases["explicit_path_ok"]["attempts"][-1]["request"]
            other = cases["ghost_ok"]
            other["attempts"][-1]["request"] = other["answer"][1]["result"]["receipt"]["request"] = request

        def wrong_specialization(cases):
            result = cases["inferred_call_ok"]["answer"][1]["result"]
            result["generics"]["copies"][0]["name"] = "first<Bool, Int>"

        def boolean_slot(cases):
            result = cases["ghost_bad"]["answer"][1]["result"]
            result["failure"]["predicateFalse"]["slot"] = False

        edits = {
            "dropped ghost": lambda c: c.pop("ghost_ok"),
            "swapped profiles": lambda c: c["explicit_path_ok"]["lowered"].reverse(),
            "stock accepted": lambda c: c["ghost_ok"].update(lowered=[None, None]),
            "wrong graph": lambda c: c["inferred_call_bad"]["files"].clear(),
            "missing ghost": lambda c: c["ghost_bad"]["stock"][1]["trace"][1]["state"].pop("#seen"),
            "jump to 1": lambda c: c["explicit_path_bad"]["stock"][1]["trace"][1]["state"].update(n=1),
            "wrong specialization": wrong_specialization,
            "wrong proof": lambda c: c["explicit_path_ok"]["attempts"][-1].update(route="proposed"),
            "wrong refutation": lambda c: c["inferred_call_bad"]["attempts"][-1].update(route="spans"),
            "wrong source route": lambda c: c["ghost_bad"]["attempts"][-1].update(route="spansC"),
            "reused request": reuse_request,
            "failed audit": lambda c: c["ghost_ok"]["attempts"][-1].update(audit=0),
            "failed replay": lambda c: c["ghost_bad"]["attempts"][-1].update(replay=0),
            "boolean audit": lambda c: c["inferred_call_bad"]["attempts"][-1].update(audit=True),
            "numeric flag": lambda c: c["ghost_bad"]["answer"][1].update(experimental=1),
            "boolean exit": lambda c: c["ghost_ok"].update(stock=[False, c["ghost_ok"]["stock"][1]]),
            "float states": lambda c: c["explicit_path_bad"]["answer"][1]["result"].update(states=2.0),
            "boolean slot": boolean_slot,
        }
        for reason, edit in edits.items():
            packet = json.loads(text)
            edit(packet["cases"])
            raw = json.dumps(packet).encode()
            pins = dict(revision=REVISION, tools=PINNED_TOOLS, run=packet["run"], sha256=sha256(raw).hexdigest())
            with self.subTest(reason=reason), self.assertRaises(ValueError):
                profile_evidence.observations(raw, pins, seen_runs=set())

    def test_external_import_and_optimized_refusal_with_only_coverage_on_pythonpath(self):
        text = self.simulate(revision=REVISION)
        for flags in ([], ["-OO"]):
            proc = subprocess.run(
                [sys.executable, "-B", *flags, "-c",
                 "import json, sys, profile_evidence; "
                 "packet = profile_evidence.validate_packet(*json.load(sys.stdin)); print(packet['run'])"],
                input=json.dumps([text, REVISION, PINNED_TOOLS]), capture_output=True, text=True,
                env=dict(os.environ, PYTHONPATH="ci/language_coverage"))
            if flags:
                self.assertEqual(proc.returncode, 1, proc)
                self.assertEqual(proc.stdout, "")
                self.assertEqual(proc.stderr.strip(), "corpus checks require assertions")
            else:
                self.assertEqual(proc.returncode, 0, proc)
                self.assertEqual(proc.stdout.strip(), json.loads(text)["run"])

    def test_earlier_unverified_attempts_also_require_integer_counts(self):
        packet = json.loads(self.simulate())
        attempts = packet["cases"]["inferred_call_ok"]["attempts"]
        attempts.insert(0, dict(attempts[0], route="proposed", reason="timeout", statement="-",
                                status="unverified", audit=False, replay=0))
        with self.assertRaisesRegex(ValueError, "attempt"):
            validate_packet(json.dumps(packet), TOOLS)

    def test_last_dumper_failure_publishes_nothing(self):
        def interrupt(tool, stem, graph):
            if (tool, stem) == (DUMPS[-1], "pattern"):
                raise OSError("dumper failed")

        for revision in (None, REVISION):
            with self.subTest(revision=revision), self.assertRaisesRegex(OSError, "dumper failed"):
                self.simulate(interrupt, revision=revision)

    def test_packet_rejects_plausible_edits(self):
        packet = json.loads(self.simulate())
        edits = {}
        reused = deepcopy(packet)
        request = reused["cases"]["inferred_call_ok"]["attempts"][0]["request"]
        other = reused["cases"]["explicit_path_ok"]
        other["attempts"][0]["request"] = other["answer"][1]["result"]["receipt"]["request"] = request
        edits["reused request"] = reused
        dropped = deepcopy(packet)
        del dropped["cases"]["ghost_bad"]
        edits["missing or unexpected model"] = dropped
        swapped = deepcopy(packet)
        swapped["cases"]["explicit_path_ok"]["lowered"].reverse()
        edits["wrong default/gate lowering"] = swapped
        altered = deepcopy(packet)
        altered["cases"]["ghost_bad"]["stock"][1]["trace"][1]["state"]["#seen"] = 1
        edits["wrong ordinary trace"] = altered
        for reason, edited in edits.items():
            text = json.dumps(edited)
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                validate_packet(text, TOOLS)
            # Optimized interpreters must refuse even before the corpus checks load.
            for flag in ("-O", "-OO"):
                with self.subTest(reason=reason, flag=flag):
                    env = dict(os.environ, PYTHONPATH=os.pathsep.join(sys.path))
                    proc = subprocess.run(
                        [sys.executable, "-B", flag, "-c",
                         "import json, sys; text, tools = json.load(sys.stdin); "
                         "from profile_controls import validate_packet; validate_packet(text, tools)"],
                        input=json.dumps([text, TOOLS]), env=env, capture_output=True, text=True)
                    self.assertEqual(proc.returncode, 1, proc)
                    self.assertEqual(proc.stdout, "")
                    self.assertIn("corpus checks require assertions", proc.stderr)

    def test_packet_binds_policy_digests_refusals_and_audit(self):
        text = self.simulate()
        for mutate in (lambda p: p["profiles"].reverse(),
                       lambda p: p["tools"].update({BIN: "0" * 64}),
                       lambda p: p["flags"].pop(),
                       lambda p: p["ordinary"].pop(),
                       lambda p: p["refusals"].pop("pattern"),
                       lambda p: p["refusals"]["guard_match"]["files"].clear(),
                       lambda p: p["refusals"]["pattern"]["lowered"].pop(),
                       lambda p: p["refusals"]["pattern"]["lowered"][1].pop("pattern_ok"),
                       lambda p: p["cases"]["ghost_ok"]["attempts"].clear(),
                       lambda p: p["cases"]["ghost_ok"]["answer"][1].update(model="ghost_bad")):
            packet = json.loads(text)
            mutate(packet)
            with self.subTest(mutate=mutate), self.assertRaises(ValueError):
                validate_packet(json.dumps(packet), TOOLS)
        with self.assertRaisesRegex(ValueError, "duplicate"):
            validate_packet('{"cases":{},' + text[1:], TOOLS)

    def test_same_receipt_and_audit_reused_across_models(self):
        with self.assertRaisesRegex(ValueError, "reused request"):
            self.simulate(reuse=("inferred_call_ok", "inferred_call_bad"))

    def test_request_reused_across_stems(self):
        # Each receipt still agrees with its own audit, and siblings stay distinct.
        for models in (("inferred_call_ok", "explicit_path_ok"), ("inferred_call_bad", "ghost_bad")):
            with self.subTest(models=models), self.assertRaisesRegex(ValueError, "reused request"):
                self.simulate(reuse=models)

    def test_each_dumper_must_refuse_both_models_on_the_requested_graph(self):
        for stem in ("guard_match", "pattern"):
            for tool in DUMPS:
                for mutate in (lambda g: g.update(entry="another.spock"),
                               lambda g: g.update(files=[]),
                               lambda g: g["models"].pop(),
                               lambda g: g["lowered"].update({stem + "_ok": None}),
                               lambda g: g["lowered"].update({stem + "_bad": "unsupported"})):
                    def change(binary, name, graph):
                        if (binary, name) == (tool, stem):
                            mutate(graph)

                    with self.subTest(stem=stem, tool=tool, mutate=mutate), self.assertRaises(ValueError):
                        self.simulate(change)

    def test_default_refusal_and_profile_order(self):
        for lowered in ([None, "unsupported ghost fields"], [None, None], ["unsupported generic functions", None],
                        ["unsupported ghost fields (other)", None], ["unsupported ghost fields", "error"]):
            with self.subTest(lowered=lowered), self.assertRaisesRegex(ValueError, "lowering"):
                check(dict(example(), lowered=lowered), fixture("first/ghost"), True, None)

    def test_wrong_graph_command_or_envelope(self):
        for mutate in (lambda c: c.update(files={fixture("first/ghost"): "0" * 64}),
                       lambda c: c["command"].append("--extra"),
                       lambda c: c["answer"][1].update(model="ghost_ok"),
                       lambda c: c["answer"][1].update(profile=[]),
                       lambda c: c["answer"][1].update(unsigned=1)):
            case = example()
            mutate(case)
            with self.subTest(mutate=mutate), self.assertRaises(ValueError):
                check(case, fixture("first/ghost"), True, None)

    def test_ordinary_target_and_witness(self):
        for mutate in (lambda s: s["outcome"].update(name="State::other"),
                       lambda s: s.update(unchecked=["State::safe"]),
                       lambda s: s["trace"][0]["state"].update(n=False),
                       lambda s: s["trace"][1]["state"].update({"#seen": 1}),
                       lambda s: s["trace"][1].update(action="State::toggle")):
            case = example()
            mutate(case["stock"][1])
            with self.subTest(mutate=mutate), self.assertRaises(ValueError):
                check(case, fixture("first/ghost"), True, None)

    def test_exits_and_failure_are_exact_integers(self):
        for field in ("stock", "answer"):
            for broken in (False, True):
                case = example(broken=broken)
                case[field][0] = broken
                with self.subTest(field=field, broken=broken), self.assertRaises(ValueError):
                    check(case, fixture("first/ghost"), broken, None)
        for slot in (False, 0.0, 1):
            case = example()
            case["answer"][1]["result"]["failure"]["predicateFalse"]["slot"] = slot
            with self.subTest(slot=slot), self.assertRaises((ValueError, AssertionError)):
                check(case, fixture("first/ghost"), True, None)

    def test_wrong_copy_or_claim(self):
        case = example("explicit_path")
        result = case["answer"][1]["result"]
        result["generics"]["copies"][0]["name"] = "identity<Bool>"
        with self.assertRaisesRegex(ValueError, "specialization"):
            check(case, fixture("first/explicit_path"), True, "identity<Int>")
        del result["generics"]
        result["receipt"]["statement"] = case["attempts"][0]["statement"] = "SourceStatementV11.Claim"
        case["attempts"][0]["route"] = "spans"
        with self.assertRaises(ValueError):
            check(case, fixture("first/explicit_path"), True, "identity<Int>")

    def test_generic_refutation_needs_composed_replay(self):
        case = example("inferred_call")
        case["attempts"][0]["route"] = "spans"
        with self.assertRaisesRegex(ValueError, "audit mismatch"):
            check(case, fixture("first/inferred_call"), True, "first<Int, Bool>")

    def test_toggle_requires_a_full_proof(self):
        case = example(broken=False)
        result = case["answer"][1]["result"]
        result.update(status="verified-full-constrained",
                      scope=dict(constraints=[["constraints", 3]], omitted=[], pending=[]))
        case["attempts"][0]["status"] = result["status"]
        with self.assertRaisesRegex(ValueError, "wrong verdict"):
            check(case, fixture("first/ghost"), False, None)

    def test_induction_proof_route_matches_the_receipt(self):
        case = example(broken=False)
        result = case["answer"][1]["result"]
        result["engine"] = "induction"
        result["receipt"]["invariants"] = "proposed"
        case["attempts"][0]["route"] = "proposed"
        check(case, fixture("first/ghost"), False, None)
        case["attempts"][0]["route"] = "symbolic"
        with self.assertRaisesRegex(ValueError, "audit mismatch"):
            check(case, fixture("first/ghost"), False, None)

    def test_missing_stale_or_mismatched_audit(self):
        case = example()
        final, = case["attempts"]
        for change in (dict(request="b" * 64), dict(model="ghost_ok"), dict(statement="other"),
                       dict(status="verified-full"), dict(reason="timeout"), dict(route="spansC"),
                       dict(audit=0), dict(replay=True)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                check(dict(case, attempts=[dict(final, **change)]), fixture("first/ghost"), True, None)
        with self.assertRaises(ValueError):
            check(dict(case, attempts=[]), fixture("first/ghost"), True, None)

    def test_timeout_can_precede_but_never_follow_a_verdict(self):
        case = example(broken=False)
        final, = case["attempts"]
        timeout = dict(final, status="unverified", reason="timeout", statement="-", audit=0, replay=0)
        check(dict(case, attempts=[timeout, final]), fixture("first/ghost"), False, None)
        with self.assertRaises(ValueError):
            check(dict(case, attempts=[final, timeout]), fixture("first/ghost"), False, None)

    def test_optimized_runner_stops_before_collection(self):
        for flags, env in [(["-O"], os.environ), (["-OO"], os.environ), ([], dict(os.environ, PYTHONOPTIMIZE="2"))]:
            proc = subprocess.run([sys.executable, "-B", *flags, Path(__file__).with_name("profile_controls.py")],
                                  env=env, capture_output=True, text=True)
            self.assertEqual(proc.returncode, 1, proc)
            self.assertEqual(proc.stdout, "")
            self.assertIn("corpus checks require assertions", proc.stderr)
            print(flags or ["PYTHONOPTIMIZE=2"], proc.returncode, proc.stderr.strip(), flush=True)


if __name__ == "__main__":
    unittest.main(verbosity=2)
