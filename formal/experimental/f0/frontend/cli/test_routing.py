"""How check.py chooses between the proof by induction and the finite route. Lean and the proposer are replaced by
stubs that end as they can. `just judge-test`."""
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
import errno
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import signal
import subprocess
import sys
import tempfile
import threading
from time import monotonic, sleep
from typing import BinaryIO
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
REQUEST = dict(graph={"files": []}, model="bag", limit=2000, consent=True, hint=None, engine=None)


def said(status: str, engine: str = "finite", *omitted: str) -> dict:
    result = dict(status=status, engine=engine)
    if status == "unverified":
        return dict(status=status, reason="resource limit", scope=None)
    if status != "verified-full":
        result["scope"] = dict(omitted=[[name, i] for i, name in enumerate(omitted)], constraints=[], pending=[])
    return result


class RecurrenceReplay(unittest.TestCase):
    def test_only_recurrence_shares_the_transition_reduction(self) -> None:
        with mock.patch.object(sys, "path", sys.path.copy()):
            modules = runpy.run_path(str(HERE.parent / "v11_recurrence" / "run.py"))["modules"]

        for count, leaves, premise in ((2, [""], "witnessed"), (35, ["0", "1"], "impossible")):
            for response in (False, True):
                sources = modules("clock", "4.0", count, response, None if response else premise)
                for p in leaves:
                    with self.subTest(count=count, response=response, leaf=p):
                        part = sources["Part" + p]
                        lines = part.splitlines()
                        safe = f"t{p}.every (goodC subject.context t) = true"
                        fair = f"t{p}.every (route subject ways) = true"
                        space = "Response" if response else "Recurrence"
                        good = f"t{p}.every ({space}.row subject rule) = true"
                        self.assertIn(f"theorem good{p} : {good} := kernel_rfl%", lines)
                        if response:
                            self.assertNotIn("moves", part)
                            self.assertIn(f"theorem safe{p} : {safe} := kernel_rfl%", lines)
                            self.assertIn(f"theorem fair{p} : {fair} := kernel_rfl%", lines)
                            continue
                        self.assertIn(f"private theorem moves{p} : {safe} ∧ {fair} := ⟨kernel_rfl%, kernel_rfl%⟩", lines)
                        self.assertIn(f"theorem safe{p} : {safe} := moves{p}.1", lines)
                        self.assertIn(f"theorem fair{p} : {fair} := moves{p}.2", lines)
                        if premise == "impossible":
                            excluded = f"t{p}.every (RecurrenceStatementV11.excludes subject rule) = true"
                            self.assertIn(f"theorem excludedAt{p} : {excluded} := kernel_rfl%", lines)


class Routing(unittest.TestCase):
    def setUp(self) -> None:
        self.check = runpy.run_path(str(HERE / "check.py"))
        self.asked: list[str] = []

    def route(self, induction: dict, finite: dict, violated: bool = False, **request: object) -> dict:
        def induced(*_: object) -> tuple:
            self.asked.append("induction")
            return induction, violated

        def searched(*_: object) -> dict:
            self.asked.append("finite")
            return finite

        self.check["check"].__globals__.update(compiler=lambda: Path("lean"), library=lambda lean: Path("lib"),
                                               induced=induced, searched=searched)
        return self.check["check"](REQUEST | request)

    def test_plain_continuation_needs_only_one_replay_per_slot_slice(self) -> None:
        plan = dict(route="slots", depth=2, continuation=True, constrained=False, maps=False, steps=False,
                    listedSteps=False, composed=False, temporal=False, past=False, branching=False, chances=False,
                    confined=False, behavior=False, fair=False, holding=[], within=[], recalled=[], odds=[],
                    forks=[], forked=False, unlikely=False)
        modules = self.check["slices"](plan, {})
        self.assertEqual({name for name in modules if name.startswith(("Part", "ContinuationAt"))},
                         {"Part00", "Part01", "Part10", "Part11"})
        self.assertIn("ContinuationStatementV11.checked", modules["Verify"][1])

        # In a 255-state tree, position 7 separates slices 000001 and 000010.
        # A retry may split their batch. The loop must stay with its separator.
        batches: dict[str, list[str]] = {}
        modules = self.check["slices"](dict(plan, states=255, depth=6, loopSizes=[[7, 65]]), batches)
        commands = [command for group in batches.values() for command in group]
        [loop] = [command for command in commands if "Fast.Continuation.both" in command]
        self.assertIn('sliceWith aside "slots_000001.json"', loop)
        self.assertIn("theorem full_s_0000 ", loop)
        self.assertIn("full_s_0000", modules["Verify"][1])

    def test_spec_wrapper_limits_leave_the_ordinary_route_available(self) -> None:
        full = said("verified-full", "induction")
        for error in (MemoryError(), subprocess.TimeoutExpired("spec_run", 1)):
            with self.subTest(error=error), tempfile.TemporaryDirectory() as tmp:
                log = Path(tmp) / "attempts"
                with mock.patch.dict(os.environ, SPOCK_SOURCE_COSTS=str(log)):
                    self.check["check"].__globals__.update(writer=lambda *_: Path("/unused"),
                                                           limited=mock.Mock(side_effect=error))
                    self.assertEqual(self.route(full, said("verified-full"), spec_rank=True,
                                                graph={"files": [], "inductive": []}), full)
                self.assertIn(type(error).__name__, log.read_text())

    def test_optimized_spec_controls_cannot_pass_on_unverified_output(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            stub = Path(tmp) / "spock"
            stub.write_text("""#!/bin/sh
echo '{"result":{"status":"unverified","receipt":{"statement":"WRONG"},"spec_rank":{}}}'
""")
            stub.chmod(0o700)
            for name in ("spec_command", "spec_controls"):
                script = HERE.parent / "v11_ranked_map" / (name + ".py")
                run = subprocess.run([sys.executable, "-B", script, stub], capture_output=True, text=True,
                                     env=dict(os.environ, PYTHONOPTIMIZE="2"))
                self.assertNotEqual(run.returncode, 0)
                self.assertIn("require assertions", run.stderr)

    def test_optimized_comparison_with_ordinary_spock_still_fails(self) -> None:
        script = "from ordinary import Comparison; c = Comparison(None, ''); c.wrong.append('they differ'); c.finish()"
        for optimize in ("0", "2"):
            with self.subTest(optimize=optimize):
                run = subprocess.run([sys.executable, "-B", "-c", script], cwd=HERE, capture_output=True, text=True,
                                     env=dict(os.environ, PYTHONOPTIMIZE=optimize))
                self.assertNotEqual(run.returncode, 0)
                self.assertIn("they differ", run.stderr)

    def test_ranked_map_replay_imports_the_map_and_rank_proofs(self) -> None:
        folder = HERE.parent / "v11_ranked_map"
        with mock.patch.object(sys, "path", [str(folder), *sys.path]):
            proof = runpy.run_path(str(folder / "ranked.py"))["proof"]

        # One unsplit piece for each obligation of a single map and its ranking.
        piece = [(0, (0, [(0, 0)]))]
        track = [0, [7], []]
        cert = dict(startFrames=[], startFrameParts=[], start=[7], startSubs=[], startParts=piece,
                    step=[0, [], [7], [], [7], []], frameParts=[], ownParts=piece, stepParts=piece,
                    map0=[0, [0, [], [], [7], [], [7], []], [7], [], [7], [], [7], []],
                    mapParts=[[piece] * 5])
        rank = dict(rank=[0, track, track, track], restParts=piece, nearParts=piece, helpParts=piece)
        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp)
            (job / "sym.json").write_text(json.dumps(cert))
            (job / "rank.json").write_text(json.dumps(rank))
            for spec, claim in ((True, "SpecRank.Proved"), (False, "RankedMap.Claim")):
                with self.subTest(spec=spec):
                    sources = proof(job, spec=spec)
                    needs, verify = sources["Verify"]
                    self.assertIn(claim, verify)
                    parts = [name for name in needs if name.startswith("Part")]
                    for name in parts:
                        self.assertIn(f"import {name}\n", verify)
                    imported = "".join(sources[name][1] for name in parts)
                    self.assertIn("movedRun", imported)
                    self.assertIn("helpRun", imported)

    def test_every_model_is_offered_to_the_proposer_and_a_full_proof_ends_there(self) -> None:
        full = said("verified-full", "induction")
        for engine in (None, {"certificate": {}}, {"large": True}):
            self.asked.clear()
            self.assertEqual(self.route(full, said("verified-full"), engine=engine), full)
            self.assertEqual(self.asked, ["induction"])

    def test_a_behavior_on_which_a_property_fails_is_not_hidden_by_a_proof_that_leaves_it_out(self) -> None:
        """Also past the cap, where a proof by induction would else end the check."""
        narrow, refuted = said("verified-projected", "induction", "properties"), said("refuted")
        lasso = dict(answers=["fails"], lasso=dict(index=0, states=[dict(x=0)], back=None))
        for engine in (dict(large=True, temporal=lasso), dict(temporal=lasso)):
            with self.subTest(engine=engine):
                self.asked.clear()
                self.assertEqual(self.route(narrow, refuted, engine=engine), refuted)
                self.assertEqual(self.asked, ["finite"])
        # A word without a behavior shows no failure.
        self.asked.clear()
        self.assertEqual(self.route(narrow, refuted, engine=dict(large=True, temporal=dict(answers=["holds"]))), narrow)

    def test_a_failure_without_a_loop_gets_the_closure_before_induction(self) -> None:
        refuted = said("refuted")
        partial = said("verified-projected", "induction", "properties")
        for engine in (dict(certificate={}, temporal=dict(answers=["holds", "fails"]), chances=True),
                       dict(certificate={}, fair=["fails"])):
            with self.subTest(engine=engine):
                self.asked.clear()
                self.assertIs(self.route(partial, refuted, engine=engine), refuted)
                self.assertEqual(self.asked, ["finite"])
                # An engine answer alone establishes nothing. Retain both fallbacks.
                self.asked.clear()
                self.assertIs(self.route(partial, said("unverified"), engine=engine), partial)
                self.assertEqual(self.asked, ["finite", "induction"])
                self.asked.clear()
                full = said("verified-full")
                self.assertIs(self.route(partial, full, engine=engine), full)
                self.assertEqual(self.asked, ["finite", "induction"])

    def test_unproved_response_slices_leave_the_safety_projection_available(self) -> None:
        projection = said("verified-projected", "finite", "properties", "fairness")
        search = self.check["searched"]
        for failure in ["Confine0Data failed", "Confine1At010 failed", "Confine0 failed"]:
            def attempt(lean, lib, request, *args, **kwargs):
                if "temporal" in request["engine"]:
                    return dict(status="unverified", reason=failure)
                return projection

            search.__globals__["attempt"] = attempt
            engine = dict(temporal=dict(answers=["holds"]), certificate={})
            self.assertEqual(search(Path("lean"), Path("lib"), REQUEST | dict(engine=engine)), projection)

    def test_a_complete_finite_property_proof_needs_no_safety_proposal(self) -> None:
        partial = said("verified-projected", "induction", "properties")
        for engine in (dict(certificate={}, temporal=dict(answers=["holds", "holds"])),
                       dict(certificate={}, fair=["holds"])):
            for status in ("verified-full", "verified-full-constrained", "refuted"):
                with self.subTest(engine=engine, status=status):
                    self.asked.clear()
                    finite = said(status)
                    self.assertIs(self.route(partial, finite, engine=engine), finite)
                    self.assertEqual(self.asked, ["finite"])

    def test_incomplete_property_replay_keeps_the_other_routes_and_conflict_check(self) -> None:
        engine = dict(certificate={}, temporal=dict(answers=["holds"]))
        full = said("verified-full", "induction")
        partial = said("verified-projected", "finite", "properties")
        for finite in (partial, said("unverified")):
            self.asked.clear()
            self.assertIs(self.route(full, finite, engine=engine), full)
            self.assertEqual(self.asked, ["finite", "induction"])
        self.asked.clear()
        conflict = self.route(said("unverified"), partial, violated=True, engine=engine)
        self.assertIn("conflicting evidence", conflict["reason"])
        self.assertEqual(self.asked, ["finite", "induction"])

    def test_history_proof_can_strengthen_a_projection_or_fall_back_to_it(self) -> None:
        engine = dict(large=True, history=True)
        partial = said("verified-projected", "induction", "properties")
        whole = said("verified-full", "induction")
        self.assertIs(self.route(partial, whole, engine=engine), whole)
        self.assertEqual(self.asked, ["finite"])
        self.asked.clear()
        self.assertIs(self.route(partial, said("unverified"), engine=engine), partial)
        self.assertEqual(self.asked, ["finite", "induction"])
        self.asked.clear()
        self.assertIs(self.route(partial, whole, engine=engine, consent=False), whole)
        self.assertEqual(self.asked, ["finite"])

    def test_a_proposal_past_its_own_limit_says_that_limit(self) -> None:
        self.assertEqual((self.check["PROOF_SECONDS"], self.check["PROPOSAL_OVERSPENT"]),
                         (600, "the attempt reached its limit of 600 CPU seconds"))
        self.assertIn("1800 CPU", self.check["OVERSPENT"])

    def test_a_violation_that_the_search_found_goes_first(self) -> None:
        refuted = said("refuted")
        self.assertEqual(self.route(said("verified-full", "induction"), refuted, engine={"trace": []}), refuted)
        self.assertEqual(self.asked, ["finite"])

    def test_without_a_proof_by_induction_the_result_is_that_of_the_finite_route(self) -> None:
        for finite in (said("verified-full"), said("verified-projected", "finite", "fairness"), said("refuted")):
            self.assertIs(self.route(said("unverified"), finite), finite)

    def test_past_the_cap_without_inductive_the_proposer_still_goes_first(self) -> None:
        large, declared = {"large": True}, said("verified-full", "induction")
        self.assertIs(self.route(said("unverified"), declared, engine=large), declared)
        self.assertEqual(self.asked, ["induction", "finite"])
        for status in ("verified-full", "verified-full-constrained", "verified-projected"):
            self.asked.clear()
            proposed = said(status, "induction")
            self.assertIs(self.route(proposed, declared, engine=large), proposed)
            self.assertEqual(self.asked, ["induction"])

    def test_past_the_cap_a_declared_proof_can_finish_before_discovery(self) -> None:
        args = dict(engine={"large": True}, graph={"files": [{"ast": {"items": [
            {"Model": {"name": {"text": "base"}, "base": None, "entries": [
                {"Set": {"key": {"text": "inductive"}, "value": {"kind": {"Seq": [1]}}}}]}},
            {"Model": {"name": {"text": "bag"}, "base": {"text": "base"}, "entries": []}}
        ]}}]})
        full = said("verified-full", "induction")
        declared = dict(full, inductive=dict(position=0, names=["holds"]))
        self.assertIs(self.route(said("unverified"), declared, **args), declared)
        self.assertEqual(self.asked, ["finite"])
        self.asked.clear()
        self.assertIs(self.route(full, said("unverified"), **args), full)
        self.assertEqual(self.asked, ["finite", "induction"])
        self.asked.clear()
        reason = "unsupported source: modules: unresolved name previously"
        rejected = dict(status="unverified", reason=reason, scope=None)
        result = self.route(said("unverified"), rejected, **args)
        self.assertEqual(self.asked, ["finite"])
        self.assertEqual(result["status"], "unverified")
        self.assertTrue(result["reason"].startswith(reason))
        self.assertIn("more than 2000", result["reason"])
        self.assertNotIn("by the proposer", result["reason"])
        self.asked.clear()
        args["graph"]["files"][0]["ast"]["items"][1]["Model"]["entries"] = [
            {"Set": {"key": {"text": "inductive"}, "value": {"kind": {"Seq": []}}}}]
        self.assertIs(self.route(full, declared, **args), full)
        self.assertEqual(self.asked, ["induction"])

    def test_a_refusal_names_every_route_that_was_tried(self) -> None:
        finite, induction = said("unverified"), dict(said("unverified"), reason="no symbolic proof: language")
        proposer = "; by the proposer: no symbolic proof: language"
        self.assertEqual(self.route(induction, finite)["reason"], "resource limit (on the finite route)" + proposer)
        advice = " (raise --experimental-source-limit to try a larger closure)"
        past = "; its states were not replayed, since there are more than 2000" + advice
        self.assertEqual(self.route(induction, finite, engine={"large": True})["reason"],
                         "resource limit (from the declared invariants)" + proposer + past)
        limit = dict(finite, reason="limit: state count, without an attempt by induction: no rule")
        self.assertEqual(self.route(induction, limit, engine={"large": True})["reason"],
                         limit["reason"] + " (on the finite route)" + proposer + past)
        # A large request still gets the advice, even when a failing behavior keeps the proposer out.
        lasso = dict(large=True, temporal=dict(answers=["fails"], lasso={}))
        for limit, engine in [(100_001, {"large": True}), (131_073, lasso), (2000, lasso)]:
            reason = self.route(induction, finite, engine=engine, limit=limit)["reason"]
            self.assertTrue(reason.endswith(f"; its states were not replayed, since there are more than {limit}" + advice),
                            reason)
        self.assertEqual(self.route(induction, finite, engine={"trace": []}), finite)

    def test_a_route_that_raises_keeps_the_reason_of_the_other_and_stops_neither(self) -> None:
        def raising(error: BaseException):
            def route(*_: object) -> None:
                raise error

            return route

        proposed = dict(said("unverified"), reason="no symbolic proof: language")
        for error, why in [(self.check["Refusal"]("no limit of memory"), "no limit of memory"),
                           (subprocess.TimeoutExpired("lean", 1), "resource timeout"), (MemoryError(), "resource limit: memory"),
                           (OSError("gone"), "checker unavailable or malformed evidence")]:
            with self.subTest(why=why):
                self.check["check"].__globals__.update(compiler=lambda: Path("lean"), library=lambda lean: Path("lib"),
                                                       induced=lambda *_: (proposed, False), searched=raising(error))
                self.assertEqual(self.check["check"](REQUEST)["reason"],
                                 f"{why} (on the finite route); by the proposer: no symbolic proof: language")
                full = said("verified-full")
                self.check["check"].__globals__.update(induced=raising(error), searched=lambda *_: full)
                self.assertIs(self.check["check"](REQUEST), full)

    def test_the_stronger_claim_is_kept(self) -> None:
        full, narrow = said("verified-full"), said("verified-projected", "induction", "fairness", "properties")
        wide = said("verified-projected", "finite", "fairness")
        self.assertIs(self.route(narrow, full), full)
        self.assertIs(self.route(narrow, wide), wide)
        self.assertIs(self.route(narrow, said("unverified")), narrow)
        less = said("verified-projected", "induction", "fairness")
        more = said("verified-projected", "finite", "fairness", "properties")
        self.assertIs(self.route(less, more), less)

    def test_a_refutation_wins_over_every_proof(self) -> None:
        refuted = said("refuted")
        self.assertIs(self.route(said("verified-projected", "induction", "fairness"), refuted), refuted)
        found = self.route(said("unverified"), said("verified-full"), violated=True)
        self.assertEqual(found["status"], "unverified")
        self.assertIn("conflicting evidence", found["reason"])


class TemporalSlices(unittest.TestCase):
    def test_unsplit_listed_steps_keep_the_per_state_table_with_a_temporal_product(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        plan = dict(route="slots", depth=0, steps=True, maps=True, holding=["4.0"],
                    listedSteps=True, constrained=False, temporal=True, behavior=False,
                    fair=False, past=False, branching=False, chances=False, confined=False,
                    composed=False, within=[], recalled=[], odds=[], forks=[], forked=False, unlikely=False)
        proof = check["slices"](plan, {})["Verify"][1]
        self.assertIn('tablec "cert.json"', proof)
        self.assertIn('refineslice listed "slots_.json" ""', proof)
        self.assertIn(" judged0)", proof)

    def test_share_transitions_with_one_product_and_keep_every_judgement(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        plan = dict(route="slots", depth=2, steps=True, maps=True, holding=["4.0", "4.1"],
                    listedSteps=False, constrained=False, temporal=True, behavior=False,
                    fair=False, past=False, branching=False, chances=False, confined=False,
                    composed=False, within=[], recalled=[], odds=[], forks=[], forked=False, unlikely=False)
        modules = check["slices"](plan, {})
        # Two passes over four slices. The ways share one of those passes.
        self.assertEqual(sum(body.count("eachslice ") + body.count("alongslice paired ") for _, body in modules.values()), 8)
        proof = modules["Verify"][1]
        for i in range(2):
            self.assertIn(f"w_ j{i}_ begins{i}", proof)
            self.assertIn(f" judged{i})", proof)


class ClosureProducts(unittest.TestCase):
    def test_a_slice_with_a_product_is_never_combined_with_another(self) -> None:
        # Four adjacent slices in one process passed its CPU limit, and the split did them again.
        check = runpy.run_path(str(HERE / "check.py"))
        for depth in (4, 6, 8):
            plan = dict(route="slots", depth=depth, steps=True, maps=True, holding=["4.0"],
                        listedSteps=False, constrained=False, temporal=True, behavior=False,
                        fair=False, past=False, branching=False, chances=False, confined=False,
                        composed=False, within=[], recalled=[], odds=[], forks=[], forked=False, unlikely=False)
            batches: dict[str, list[str]] = {}
            modules = check["slices"](plan, batches)
            parts = [body for name, (_, body) in modules.items() if name.startswith("Part")]
            self.assertEqual(len(parts), 2 ** depth)
            self.assertEqual({body.count("alongslice paired ") for body in parts}, {1})
            self.assertEqual(batches, {})

    def test_one_product_uses_the_closure_parts_and_both_are_required(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        plan = dict(route="slots", depth=2, steps=True, maps=True, holding=["4.0", "4.1"],
                    listedSteps=False, constrained=False, temporal=True, behavior=False,
                    fair=False, past=False, branching=False, chances=False, confined=False,
                    composed=False, within=[], recalled=[], odds=[], forks=[], forked=False, unlikely=False)
        modules = check["slices"](plan, {})
        parts = {f"Part{at}" for at in ("00", "01", "10", "11")}
        self.assertEqual(modules["Product0"][0], parts)
        for part in parts:
            self.assertIn("Product0Data", modules[part][0])
            self.assertNotIn("Product1Data", modules[part][0])
        self.assertEqual(len(modules["Product1"][0]), len(parts))
        self.assertTrue({"Product0", "Product1"} <= modules["Verify"][0])


class FiniteFallback(unittest.TestCase):
    def run_searched(self, engine: dict, outcomes: dict[tuple[bool, bool], dict]) -> tuple[dict, list[tuple[bool, bool]]]:
        check = runpy.run_path(str(HERE / "check.py"))
        tried: list[tuple[bool, bool]] = []

        def fake_attempt(lean: Path, lib: Path, req: dict, digest: str | None = None,
                         plain: bool = False, routes: list[str] | None = None, **_: object) -> dict:
            eng = req.get("engine") or {}
            key = ("fair" in eng, "temporal" in eng)
            tried.append(key)
            return outcomes[key]

        check["searched"].__globals__["attempt"] = fake_attempt
        result = check["searched"](Path("lean"), Path("lib"), REQUEST | dict(engine=engine))
        return result, tried

    def test_fair_refinement_is_kept_when_layered_temporal_replay_fails(self) -> None:
        engine = dict(certificate=dict(nodes=[]), fair=["holds"], temporal=dict(answers=["holds"]))
        fair_kept = said("verified-projected", "finite", "properties", "fairness")
        fair_kept["refinements"] = [dict(open=False)]
        plain = said("verified-projected", "finite", "properties", "fairness", "refines")
        for reason in ("Product0At0000 failed", "WaysAt0000 failed", "resource timeout", "resource limit"):
            with self.subTest(reason=reason):
                failed = dict(status="unverified", reason=reason, scope=None)
                result, tried = self.run_searched(engine, {
                    (True, True): failed,
                    (True, False): fair_kept,
                    (False, True): failed,
                    (False, False): plain,
                })
                self.assertIs(result, fair_kept)
                self.assertEqual(tried, [(True, True), (True, False)])

    def test_temporal_property_is_kept_when_fair_refinement_fails(self) -> None:
        engine = dict(certificate=dict(nodes=[]), fair=["holds"], temporal=dict(answers=["holds"]))
        temporal_kept = said("verified-projected", "finite", "refines", "fairness")
        plain = said("verified-projected", "finite", "properties", "fairness", "refines")
        for reason in ("Fair0 failed", "Stations0 failed", "resource timeout", "resource limit"):
            with self.subTest(reason=reason):
                failed = dict(status="unverified", reason=reason, scope=None)
                result, tried = self.run_searched(engine, {
                    (True, True): failed,
                    (True, False): failed,
                    (False, True): temporal_kept,
                    (False, False): plain,
                })
                self.assertIs(result, temporal_kept)
                self.assertEqual(tried, [(True, True), (True, False), (False, True)])

    def test_resource_messages_follow_the_failed_module_across_retries(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        model = dict(name=dict(text="bag"), span=dict(lo=53, hi=129))
        entry = dict(path="queue.spock", ast=dict(items=[dict(Model=model)]))
        request = dict(REQUEST, graph=dict(entry=entry["path"], files=[entry]),
                       engine=dict(certificate={}, temporal=dict(answers=["holds"])))
        plan = dict(route="slots", depth=1, composed=False, constrained=False, steps=False, maps=False,
                    behavior=False, past=False, branching=False, chances=False, confined=False, fair=False,
                    temporal=False, listedSteps=False, forked=False, unlikely=False, safe=True,
                    within=[], recalled=[], odds=[], forks=[], holding=[], keeping=[], states=3, ms=1)

        def limited(cmd, seconds, timeout, log: Path, cwd: Path, env, memory) -> tuple:
            if log.stem == "Propose":
                if "temporal" in json.loads((cwd / "engine.json").read_bytes()):
                    raise subprocess.TimeoutExpired(cmd, timeout)
                (cwd / "plan.json").write_text(json.dumps(plan))
            if log.stem == "Part0":
                raise MemoryError()
            return 0, dict(cpu_s=1.0, peak_mb=10.0)

        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict(check["searched"].__globals__, limited=limited):
            log = Path(tmp) / "attempts.jsonl"
            with mock.patch.dict(os.environ, SPOCK_SOURCE_COSTS=str(log)):
                result = check["searched"](Path("lean"), Path(tmp), request, "x")
            rows = [json.loads(line) for line in log.read_text().splitlines()]
        where = " for model bag at queue.spock byte 53"
        expected = "resource limit during closure replay (Part0)" + where
        self.assertEqual([row["reason"] for row in rows], ["resource timeout during proposal (Propose)" + where, expected])
        self.assertEqual(result, dict(status="unverified", reason=expected, scope=None))

    def test_plain_safety_runs_only_after_both_fair_and_temporal_fail(self) -> None:
        engine = dict(certificate=dict(nodes=[]), fair=["holds"], temporal=dict(answers=["holds"]))
        failed = dict(status="unverified", reason="resource timeout", scope=None)
        plain = said("verified-projected", "finite", "properties", "fairness", "refines")
        result, tried = self.run_searched(engine, {
            (True, True): failed,
            (True, False): failed,
            (False, True): failed,
            (False, False): plain,
        })
        self.assertIs(result, plain)
        self.assertEqual(tried, [(True, True), (True, False), (False, True), (False, False)])


class AttemptReasons(unittest.TestCase):
    def line(self, result: dict, note: str | None = None, **request: object) -> dict:
        check = runpy.run_path(str(HERE / "check.py"))
        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp)
            (job / "plan.json").write_text(json.dumps(dict(route="whole")))
            if note is not None:
                (job / "selection.json").write_text(note)
            log = job / "attempts.jsonl"
            with mock.patch.dict(os.environ, SPOCK_SOURCE_COSTS=str(log)):
                check["logged"](lambda: check["attempt_line"](job, REQUEST | request, {"request": b"x"}, result, None))
            return json.loads(log.read_text())

    def test_projection_logs_the_settings_without_changing_the_result(self) -> None:
        result = said("verified-projected", "induction", "fairness", "properties", "inductive")
        before = json.dumps(result)
        reason = self.line(result)["reason"]
        self.assertIn("induction", reason)
        self.assertIn("fairness@0", reason)
        self.assertIn("properties@1", reason)
        self.assertIn("inductive@2", reason)
        self.assertEqual(json.dumps(result), before)

    def test_projection_locates_the_effective_setting_and_explains_the_orbit_limit(self) -> None:
        def setting(key: str, lo: int, size: int) -> dict:
            return dict(Set=dict(key=dict(text=key), span=dict(lo=lo, hi=lo + 20),
                                 value=dict(kind=dict(Seq=[{}] * size))))

        base = dict(name=dict(text="parent"), base=None, entries=[
            setting("properties", 10, 1), setting("symmetry", 40, 1)])
        child = dict(name=dict(text="bag"), base=dict(text="parent"), entries=[setting("symmetry", 80, 2)])
        graph = dict(files=[dict(path="model.spock", ast=dict(items=[dict(Model=base), dict(Model=child)]))])
        result = said("verified-projected", "finite", "properties", "symmetry")
        reason = self.line(result, graph=graph)["reason"]
        self.assertIn("properties@0 at model.spock bytes 10..30", reason)
        self.assertIn("symmetry@1 at model.spock bytes 80..100", reason)
        self.assertIn("orbit replay requires one symmetric type, got 2", reason)
        self.assertNotIn("40..60", reason)

        child["entries"].clear()
        result["refinements"] = [dict(position=2)]
        reason = self.line(result, graph=graph)["reason"]
        self.assertIn("symmetry@1 at model.spock bytes 40..60", reason)
        self.assertIn("orbit replay does not cover refinements", reason)
        self.assertNotIn("got 2", reason)

    def test_projection_without_source_still_names_the_missing_symmetry_proof(self) -> None:
        result = said("verified-projected", "induction", "symmetry")
        self.assertIn("no proof of symmetry under atom renaming", self.line(result)["reason"])

    def test_only_the_engine_can_report_that_finite_replay_was_too_large(self) -> None:
        result = said("verified-projected", "induction", "properties", "fairness")
        self.assertNotIn("2000", self.line(result)["reason"])
        reason = self.line(result, engine={"large": True})["reason"]
        self.assertIn("2000", reason)
        self.assertIn("no property ranking", reason)

    def test_the_size_signal_survives_replacing_the_engine_with_a_proposal(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        proposed = check["Proposed"](fixture=None, covers={}, cost=dict(cpu_s=0.0, peak_mb=0), begun=0.0, large=True)
        result = said("verified-projected", "induction", "properties")
        with tempfile.TemporaryDirectory() as tmp:
            line = check["attempt_line"](Path(tmp), REQUEST | dict(engine={"induction": {}}),
                                         {"request": b"x"}, result, proposed)
        self.assertIn("2000", line["reason"])

    def test_only_open_occurrences_and_pending_requests_are_explained(self) -> None:
        result = said("verified-projected", "finite", "properties", "refines")
        result["temporal"] = dict(properties=[
            dict(position=0, index=0, standing="selected", open=False),
            dict(position=0, index=1, standing={"unsupported": "nested binder"}, open=True),
        ])
        result["scope"]["pending"] = [[1, ["target"], ["State", "view"]]]
        reason = self.line(result)["reason"]
        self.assertNotIn("properties@0[0]", reason)
        self.assertIn("properties@0[1]", reason)
        self.assertIn("nested binder", reason)
        self.assertIn("State::view", reason)

    def test_a_partial_certificate_keeps_only_a_matching_product_note(self) -> None:
        result = said("verified-projected", "finite", "properties")
        closed = dict(position=0, index=0, standing="selected", open=False)
        remaining = dict(position=0, index=1, standing="selected", open=True)
        result["behavior"] = dict(properties=[closed, remaining])
        for entry in (remaining, closed):
            note = json.dumps(dict(why="product exceeds budget", properties=[entry]))
            reason = self.line(result, note)["reason"]
            self.assertEqual("product exceeds budget" in reason, entry["open"])
            self.assertIn("properties@0[1]", reason)
            self.assertNotIn("properties@0[0]", reason)

    def test_pending_refinement_keeps_fairness_open_after_the_property_is_proved(self) -> None:
        result = said("verified-projected", "finite", "fairness", "refines")
        result["confined"] = dict(properties=[dict(position=2, index=0, standing={"selected": ["live"]}, open=False)])
        result["scope"]["pending"] = [[1, ["target"], ["State", "view"]]]
        reason = self.line(result)["reason"]
        self.assertNotIn("no temporal proof", reason)
        self.assertIn("fairness@0", reason)
        self.assertIn("refines@1 pending for target via State::view", reason)

    def test_a_ranking_has_a_property_position_instead_of_a_list_of_open_properties(self) -> None:
        result = said("verified-projected", "induction", "rankings", "refines")
        result["ranking"] = dict(position=0, index=1, properties=3, property="responds", helper="answer", fairness=4)
        reason = self.line(result)["reason"]
        self.assertIn("rankings@0[1]", reason)
        self.assertIn("responds", reason)

    def test_an_incomplete_selection_note_keeps_the_attempt_and_its_omissions(self) -> None:
        result = said("verified-projected", "finite", "properties")
        self.assertIn("properties@0", self.line(result, "{")["reason"])

    def test_a_finite_attempt_without_a_temporal_answer_identifies_the_missing_input(self) -> None:
        result = said("verified-projected", "finite", "properties", "fairness")
        line = self.line(result, engine={"certificate": {}})
        self.assertEqual(line["omitted"], result["scope"]["omitted"])
        self.assertIn("no temporal answer supplied", line["reason"])
        self.assertNotIn("no temporal answer supplied", self.line(result, engine={"temporal": {}})["reason"])

    def test_an_interruption_leaves_a_reason_and_still_ends_the_attempt(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "attempts.jsonl"
            with mock.patch.dict(os.environ, SPOCK_SOURCE_COSTS=str(log)), self.assertRaises(SystemExit):
                with mock.patch.dict(check["attempt"].__globals__, propose=mock.Mock(side_effect=SystemExit(1))):
                    check["attempt"](Path("lean"), Path(tmp), REQUEST, digest="x")
            line = json.loads(log.read_text())
            self.assertEqual(line["status"], "unverified")
            self.assertIn("interrupted", line["reason"])

    def test_progress_skips_settings_a_whole_progress_proof_cannot_cover(self) -> None:
        progress = runpy.run_path(str(HERE / "check.py"))["progress"]
        request = REQUEST | dict(progress=dict(constrained=False, properties=1, strong=[False]))
        temporal = ("properties", "fairness")
        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict(progress.__globals__, progress_job=lambda *_: {}):
            log = Path(tmp) / "attempts.jsonl"
            with mock.patch.dict(os.environ, SPOCK_SOURCE_COSTS=str(log)):
                for setting in ("hidden", "inductive"):
                    omitted = said("verified-projected", "induction", *temporal, setting)
                    covered = said("verified-projected", "finite", *temporal)
                    covered[setting] = dict(position=2, names=["action_or_predicate"])
                    for previous in (omitted, covered):
                        self.assertIs(progress(Path("lean"), Path(tmp), request, setting, previous), previous)
                logged = said("verified-projected", "finite", *temporal)
                logged["trace"] = dict(evidence="declaration only", log=dict(position=3, names=["decode"]))
                self.assertIs(progress(Path("lean"), Path(tmp), request, "log", logged), logged)
                steps = said("verified-projected", "induction", *temporal, "step_properties")
                self.assertIs(progress(Path("lean"), Path(tmp), request, "steps", steps), steps)
            self.assertEqual([json.loads(line)["request"] for line in log.read_text().splitlines()], ["steps"])

    def test_progress_reports_its_own_failure_and_never_logs_a_stale_success(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        progress = check["progress"]
        request = REQUEST | dict(progress=dict(constrained=False, properties=1, strong=[False]))
        previous = said("verified-projected", "induction", "properties", "fairness")
        stale = dict(status="verified-full", receipt=dict(request="other", statement="ProgressStatementV11.Claim"))

        def selector(lean: Path, lib: Path, job: Path, asked: dict, digest: str) -> dict[str, bytes]:
            if digest == "open":
                (job / "progress.log").write_text("reader: a part of a property has no rule\n")
            else:
                (job / "audited.json").write_text(json.dumps(stale))
            return {"request": digest.encode()}

        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict(progress.__globals__, progress_job=selector):
            log = Path(tmp) / "attempts.jsonl"
            with mock.patch.dict(os.environ, SPOCK_SOURCE_COSTS=str(log)):
                self.assertIs(progress(Path("lean"), Path(tmp), request, "open", previous), previous)
                with self.assertRaisesRegex(check["Refusal"], "stale receipt"):
                    progress(Path("lean"), Path(tmp), request, "stale", previous)
            rows = [json.loads(line) for line in log.read_text().splitlines()]
            self.assertEqual([row["reason"] for row in rows], ["reader: a part of a property has no rule", "stale receipt"])
            for row in rows:
                self.assertEqual((row["route"], row["status"], row["statement"]), ("progress", "unverified", "-"))

    def test_completed_attempts_keep_their_existing_reason(self) -> None:
        for status in ("verified-full", "verified-full-constrained", "refuted", "assumptions-checked"):
            with self.subTest(status=status):
                self.assertEqual(self.line(dict(status=status))["reason"], "-")
        self.assertEqual(self.line(said("unverified"))["reason"], "resource limit")
        self.assertEqual(self.line(dict(status="verified-projected", reason="existing"))["reason"], "existing")


class SymbolicRefusals(unittest.TestCase):
    def refusal(self, detail: str, report: dict, *, bare_override: bool = False) -> str:
        def setting(key: str, path: str, lo: int, *, bare: bool = False) -> dict:
            span = dict(lo=lo, hi=lo + len(path))
            segments = [dict(text=name) for name in path.split("::")]
            expr = dict(kind=dict(Path=dict(segments=segments)), span=span)
            return dict(Set=dict(key=dict(text=key), value=expr if bare else dict(kind=dict(Seq=[expr]))))

        parent = dict(name=dict(text="base"), base=None, entries=[setting("constraints", "S::bound", 20)])
        model = dict(name=dict(text="bag"), base=dict(text="base"), span=dict(lo=50, hi=120),
                     entries=[setting("invariants", "S::safe", 90)])
        if bare_override:
            parent["entries"] = [setting("invariants", "S::always_ok", 20)]
            model["entries"] = [setting("invariants", "S::breaks_step", 90, bare=True)]
        graph = dict(models=["base", "bag"], files=[dict(path="sample.spock", ast=dict(
            items=[dict(Model=parent), dict(Model=model)]))])
        check = runpy.run_path(str(HERE / "check.py"))

        def select(lean, lib, job, name, budget):
            (job / "plan.json").write_text(json.dumps(dict(route="symbolic", past=False, edges=None, requests=None)))
            (job / "packet.json").write_text("{}")

        def fail(cmd, seconds, timeout, log, cwd, env, memory):
            log.write_text("uncaught exception: " + detail)
            (cwd / "sym.json.failure").write_text(json.dumps(report))
            return 1, dict(cpu_s=0.1, peak_mb=1)

        check["attempt"].__globals__.update(compile_module=select, limited=fail, writer=lambda *_: Path("symhint"))
        with tempfile.TemporaryDirectory() as tmp:
            result = check["attempt"](Path("lean"), Path(tmp), REQUEST | dict(graph=graph), digest="x")
        self.assertEqual(result["status"], "unverified")
        self.assertNotIn("receipt", result)
        return result["reason"]

    def test_lost_clause_names_the_source_predicate_after_constraints(self) -> None:
        detail = "predicate 7 is lost: 3: [6,[1,0]]"
        report = dict(phase="step", obligation=detail, refutes_model=False, lost=dict(invariant=1, clause=2))
        reason = self.refusal(detail + "\n  at s.x=1", report)
        self.assertIn("step obligation", reason)
        self.assertIn("invariants[0] S::safe at sample.spock bytes 90..97", reason)
        self.assertIn("clause 2", reason)
        self.assertIn("s.x=1", reason)
        self.assertNotIn("[6,[1,0]]", reason)
        report.update(phase="start", lost=dict(invariant=0, clause=0))
        reason = self.refusal(detail, report)
        self.assertIn("start obligation", reason)
        self.assertIn("constraints[0] S::bound at sample.spock bytes 20..28", reason)

    def test_bare_invariant_overrides_the_parent_list_in_a_step_refusal(self) -> None:
        detail = "predicate 0 is lost: 0"
        report = dict(phase="step", obligation=detail, refutes_model=False, lost=dict(invariant=0, clause=0))
        reason = self.refusal(detail, report, bare_override=True)
        self.assertIn("step obligation, invariants[0] S::breaks_step at sample.spock bytes 90..104, clause 0", reason)
        self.assertNotIn("S::always_ok", reason)

    def test_a_different_or_unusable_writer_report_cannot_relabel_the_failure(self) -> None:
        detail = "predicate 7 is lost: 3: [6,[1,0]]"
        report = dict(phase="step", obligation=detail, refutes_model=False, lost=dict(invariant=1, clause=2))
        for bad in ({}, dict(report, obligation="a fact is lost"), dict(report, refutes_model=True),
                    dict(report, lost=dict(invariant=-1, clause=2)), dict(report, lost=None)):
            with self.subTest(report=bad):
                self.assertEqual(self.refusal(detail, bad), "no symbolic certificate: " + detail)


class Proposer(unittest.TestCase):
    """A proposer that crashes, hangs or proposes nothing gives no proof, and leaves a line in the log."""

    def test_no_end_of_the_proposer_is_a_proof(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        model = dict(name=dict(text="bag"), span=dict(lo=53, hi=129))
        entry = dict(path="queue.spock", ast=dict(items=[dict(Model=model)]))
        request = dict(REQUEST, graph=dict(entry=entry["path"], files=[entry]))
        receipts = dict(
            open=dict(outcome="open", kind="no-witness", detail="a predicate is lost", last_failed="-"),
            budget=dict(outcome="open", kind="budget", detail="discovery stopped at its limit of 120 CPU s",
                        last_failed="step: result faults (unknown, no step is known)"),
            violation=dict(outcome="violation", detail="violation 4"),
            garbage="{",
        )

        def stopped(how: object):
            def limited(cmd, seconds, timeout, log: Path, cwd: Path, env, memory=None) -> tuple:
                if isinstance(how, BaseException):
                    raise how
                log.write_text("Traceback\nboom")
                if how == "crash":
                    return 1, dict(cpu_s=1.0, peak_mb=10.0)
                text = receipts[how]
                (cwd / "receipt.json").write_text(text if isinstance(text, str) else json.dumps(text))
                return 0, dict(cpu_s=1.0, peak_mb=10.0)

            return limited

        for how in ("crash", "open", "budget", "violation", "garbage", subprocess.TimeoutExpired("lean", 1), MemoryError()):
            check["induced"].__globals__.update(limited=stopped(how), writer=lambda *_: Path("/bin/true"),
                                                attempt=lambda *_, **__: self.fail("a proof was tried"))
            with self.subTest(how=str(how)), tempfile.TemporaryDirectory() as tmp:
                log = Path(tmp) / "costs.jsonl"
                with mock.patch.dict(os.environ, SPOCK_SOURCE_COSTS=str(log)):
                    result, violated = check["induced"](Path("lean"), Path(tmp), request, "0" * 64)
                self.assertEqual(result["status"], "unverified")
                self.assertTrue(result["reason"].startswith("no symbolic proof: "), result)
                self.assertEqual(violated, how == "violation")
                if how == "budget":
                    self.assertEqual(result["reason"], "no symbolic proof: budget: discovery stopped at its limit of "
                                     "120 CPU s for model bag at queue.spock byte 53, last reported obligation: "
                                     "step: result faults (unknown, no step is known)")
                elif how == "open":
                    self.assertEqual(result["reason"], "no symbolic proof: no-witness: a predicate is lost "
                                     "for model bag at queue.spock byte 53")
                elif how == "violation":
                    self.assertEqual(result["reason"], "no symbolic proof: -: violation 4")
                (line,) = [json.loads(x) for x in log.read_text().splitlines()]
                self.assertEqual((line["route"], line["status"], line["statement"]), ("proposed", "unverified", "-"))
                self.assertEqual(line["reason"], result["reason"])
                self.assertIn("wall_s", line)
                self.assertIn("discovery_cpu_s", line)
                self.assertNotIn("proof_cpu_s", line)

    def test_the_line_of_a_proposal_has_what_its_proof_limit_counts(self) -> None:
        """Without the search of the proposer, which has a limit of its own."""
        check = runpy.run_path(str(HERE / "check.py"))
        of = lambda cpu: dict(processes=1, cpu_s=cpu, peak_mb=1.0)  # noqa: E731
        check["attempt_line"].__globals__.update(costs=lambda _: dict(proposal=of(7.0), replay=of(400.0), audit=of(9.0)))
        proposed = check["Proposed"](fixture=None, covers={}, cost=dict(cpu_s=100.0, peak_mb=1.0), begun=0.0)
        inputs = {"request": b"0" * 64}
        with tempfile.TemporaryDirectory() as tmp:
            line = check["attempt_line"](Path(tmp), REQUEST, inputs, dict(status="unverified"), proposed)
        self.assertEqual((line["proof_cpu_s"], line["discovery_cpu_s"], line["proposal"]["cpu_s"]), (407.0, 100.0, 107.0))


class Library(unittest.TestCase):
    def test_writer_seal_covers_the_tail_without_allocating_the_whole_program(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        with tempfile.TemporaryDirectory() as tmp:
            cache = Path(tmp)
            place = cache / "writer"
            place.mkdir()
            program = place / "symhint"
            payload = b"x" * (8 << 20) + b"!"
            program.write_bytes(payload)
            (cache / "seal.json").write_bytes(b"{}")
            seal = dict(library=sha256(b"{}").hexdigest(), program=sha256(payload).hexdigest())
            (place / "seal.json").write_text(json.dumps(seal))

            # Measure Python allocations in a fresh process, excluding imports and fixture setup.
            script = """
import check, sys, tracemalloc
from pathlib import Path
cache = Path(sys.argv[1])
tracemalloc.start()
check.writer(cache / "lean", cache / "lib")
print(tracemalloc.get_traced_memory()[1])
"""
            peak = subprocess.check_output([sys.executable, "-B", "-c", script, tmp], cwd=HERE)
            self.assertLess(int(peak), len(payload), "checking the seal allocated the entire writer")
            with program.open("r+b") as f:
                f.seek(-1, os.SEEK_END)
                f.write(b"?")
            with self.assertRaisesRegex(check["Refusal"], "stale cache"):
                check["writer"](cache / "lean", cache / "lib")
            other = program.rename(place / "other")
            other.write_bytes(payload)
            program.symlink_to(other)
            with self.assertRaisesRegex(check["Refusal"], "stale cache"):
                check["writer"](cache / "lean", cache / "lib")

    def test_changed_sources_build_a_new_library_but_cached_drift_still_refuses(self) -> None:
        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict(os.environ, HOME=tmp):
            check = runpy.run_path(str(HERE / "check.py"))
            library = check["library"]
            lean = Path(tmp) / "lean"
            lean.write_text("compiler")
            source = Path(tmp) / "Example.lean"

            def build(compiler: Path, lib: Path) -> None:
                # Only substitute compilation. Exercise publication and validation on disk.
                (lib / source.name).write_bytes(source.read_bytes())
                (lib / "Example.olean").write_bytes(compiler.read_bytes() + source.read_bytes())

            library.__globals__.update(SOURCES={"Example": source}, build=build)
            source.write_text("def exampleValue := 1\n")
            first = library(lean)
            source.write_text("def exampleValue := 2\n")
            try:
                second = library(lean)
            except check["Refusal"] as error:
                self.fail(f"the next check should rebuild after a source change: {error}")
            self.assertEqual((second / source.name).read_bytes(), source.read_bytes())
            self.assertEqual((first / source.name).read_text(), "def exampleValue := 1\n")
            (second / "Example.olean").write_bytes(b"drift")
            with self.assertRaisesRegex(check["Refusal"], "stale cache"):
                library(lean)

            # A source update between selecting the location and copying the
            # inputs must not publish a library under the previous key.
            def changed(compiler: Path, lib: Path) -> None:
                source.write_text("def exampleValue := 4\n")
                build(compiler, lib)

            source.write_text("def exampleValue := 3\n")
            library.__globals__["build"] = changed
            with self.assertRaisesRegex(check["Refusal"], "source changed during build"):
                library(lean)
            source.write_text("def exampleValue := 3\n")
            library.__globals__["build"] = build
            self.assertEqual((library(lean) / source.name).read_bytes(), source.read_bytes())

    def test_concurrent_first_checks_use_only_a_matching_library(self) -> None:
        for same in (True, False):
            with (self.subTest(same_compiler=same), tempfile.TemporaryDirectory() as tmp,
                  mock.patch.dict(os.environ, HOME=tmp)):
                check = runpy.run_path(str(HERE / "check.py"))
                library = check["library"]
                source = Path(tmp) / "Example.lean"
                source.write_text("def exampleValue := 1\n")
                lean, other = Path(tmp) / "lean", Path(tmp) / "other"
                lean.write_text("first compiler")
                other.write_text("different compiler")
                ready = threading.Barrier(2, timeout=10)

                def build(compiler: Path, lib: Path) -> None:
                    # Stand in for compilation only. Both jobs saw a cold cache before either publishes.
                    (lib / source.name).write_bytes(source.read_bytes())
                    (lib / "Example.olean").write_bytes(compiler.read_bytes())
                    ready.wait()

                library.__globals__.update(SOURCES={"Example": source}, build=build)
                with ThreadPoolExecutor(2) as pool:
                    jobs = [pool.submit(library, compiler) for compiler in (lean, lean if same else other)]
                if same:
                    self.assertEqual(jobs[0].result(), jobs[1].result())
                else:
                    winner, loser = sorted(jobs, key=lambda job: job.exception() is not None)
                    self.assertTrue(winner.result().is_dir())
                    with self.assertRaisesRegex(check["Refusal"], "stale cache"):
                        loser.result()


class Writers(unittest.TestCase):
    """The programs of the proposer have most modules in common. The compilers are stubs that note what they are asked for,
    and stop at a module or fail on it if told to. native.py, the cache, the locks and the seals are the real ones."""

    IMPORTS = dict(SymValue=(), SymHint=("SymValue",), RankSym=("SymValue",), RankHint=("SymHint", "RankSym"),
                   Probe=("SymHint",), KeyRequest=("RankHint",))
    LEAN = """#!/bin/sh
at=$(dirname "$0"); echo "$5" >> "$at/compiled"
while [ -e "$at/wait-$5" ]; do sleep 0.02; done
if [ -e "$at/fail-$5" ]; then printf 'half of' > "$4"; exit 1; fi
{ echo "C of $5"; cat "$5"; } > "$4"
"""
    LEANC = """#!/bin/sh
at=$(dirname "$0")
if [ "$1" = -c ]; then cp "$5" "$4"; exit; fi
program=$2; shift 2
if [ -e "$at/fail-$(basename "$program")" ]; then echo half > "$program"; exit 1; fi
cat "$@" > "$program"; chmod +x "$program"
"""

    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.top = Path(directory.name)
        self.tools = self.top / "tools"
        self.tools.mkdir()
        for name, text in (("lean", self.LEAN), ("leanc", self.LEANC)):
            (self.tools / name).write_text(text)
            (self.tools / name).chmod(0o755)
        self.lean = self.tools / "lean"
        self.check = runpy.run_path(str(HERE / "check.py"))
        self.names = tuple(self.check["DISCOVERY"])

    def fresh(self, name: str = "cache") -> Path:
        """The library of a new cache."""
        lib = self.top / name / "lib"
        lib.mkdir(parents=True)
        for module, needs in self.IMPORTS.items():
            (lib / f"{module}.lean").write_text("".join(f"import {need}\n" for need in needs) + f"-- {module}\n")
        (lib.parent / "seal.json").write_text("{}")
        return lib

    def compiled(self) -> list[str]:
        log = self.tools / "compiled"
        return sorted(log.read_text().split()) if log.exists() else []

    def programs(self, lib: Path) -> dict[str, bytes]:
        """What is published. Every folder has to be whole."""
        found = {}
        for name in self.names:
            place = lib.parent / ("writer" if name == "symhint" else name)
            if place.exists():
                self.assertEqual({p.name for p in place.iterdir()}, {name, "seal.json"})
                found[name] = self.check["writer"](self.lean, lib, name).read_bytes()
        return found

    def alone(self) -> dict[str, bytes]:
        """Each program compiled for itself, as a caller gets it that needs no other."""
        made = {name: self.check["writer"](self.lean, self.fresh(f"alone-{name}"), name).read_bytes() for name in self.names}
        (self.tools / "compiled").unlink()
        return made

    def proposal(self, lib: Path) -> str:
        """Ask the proposer, which here ends at once. Its reason."""
        def ended(cmd: list, seconds: int, timeout: float, log: Path, *_: object) -> tuple[int, dict]:
            log.write_text("ended")
            return 1, dict(cpu_s=0.0, peak_mb=0.0)

        with mock.patch.dict(self.check["proposal"].__globals__, limited=ended):
            return self.check["proposal"](self.lean, lib, REQUEST, 0.0)[2]

    def start(self, lib: Path) -> subprocess.Popen:
        """Another process that needs all of them, in a group of its own."""
        script = ("import check, sys\nfrom pathlib import Path\nlean, lib = map(Path, sys.argv[1:])\n"
                  "for name in check.DISCOVERY: check.writer(lean, lib, name, check.DISCOVERY)")
        child = subprocess.Popen([sys.executable, "-B", "-c", script, self.lean, lib], cwd=HERE, start_new_session=True)

        def end() -> None:
            if child.poll() is None:
                os.killpg(child.pid, signal.SIGKILL)
            child.wait()

        self.addCleanup(end)
        return child

    def until(self, child: subprocess.Popen, done: Callable[[], bool]) -> None:
        end = monotonic() + 60
        while not done():
            self.assertIsNone(child.poll(), "the process ended")
            self.assertLess(monotonic(), end, "nothing happened")
            sleep(0.01)

    def test_the_proposer_compiles_each_module_once_and_gets_the_same_programs(self) -> None:
        alone, lib = self.alone(), self.fresh()
        self.assertIn("the proposer stopped with 1", self.proposal(lib))
        mains = [self.check["DISCOVERY"][name][0] + "Main" for name in self.names]
        self.assertEqual(self.compiled(), sorted(f"{m}.lean" for m in (*self.IMPORTS, *mains)))
        self.assertEqual(self.programs(lib), alone)

    def test_a_caller_that_needs_one_program_waits_for_no_other(self) -> None:
        lib = self.fresh()
        self.check["writer"](self.lean, lib, "symhint")
        self.assertEqual(self.compiled(), ["SymHint.lean", "SymHintMain.lean", "SymValue.lean"])
        self.assertEqual(list(self.programs(lib)), ["symhint"])
        # Nor while another process compiles all of them: that one gives it away as soon as it is there.
        lib = self.fresh("other")
        (self.tools / "compiled").unlink()
        for module in ("SymValue", "RankSym"):
            (self.tools / f"wait-{module}.lean").touch()
        child = self.start(lib)
        self.until(child, lambda: "SymValue.lean" in self.compiled())
        with ThreadPoolExecutor(1) as pool:
            waiting = pool.submit(self.check["writer"], self.lean, lib, "symhint")
            sleep(0.3)
            self.assertFalse(waiting.done())
            (self.tools / "wait-SymValue.lean").unlink()
            try:
                self.assertTrue(waiting.result(60).is_file())
                self.assertIsNone(child.poll())
            finally:
                (self.tools / "wait-RankSym.lean").unlink()

    def test_a_program_that_cannot_be_built_leaves_the_others_and_is_named(self) -> None:
        full = OSError(errno.ENOSPC, "No space left on device")
        sealed = self.check["sealed"]
        alone = self.alone()

        def no_room(cache: Path, place: Path, named: str) -> dict[str, str]:
            if named == "rankhint":
                raise full
            return sealed(cache, place, named)

        for what, file, seal, bad in (("half a C file", "fail-RankSym.lean", sealed, ("rankhint", "request")),
                                      ("half a program", "fail-rankhint", sealed, ("rankhint",)),
                                      ("a full disk", "none", no_room, ("rankhint",))):
            with self.subTest(what), mock.patch.dict(self.check["writer"].__globals__, sealed=seal):
                lib = self.fresh(what)
                (self.tools / file).touch()
                for name in self.names:
                    if name not in bad:
                        self.check["writer"](self.lean, lib, name, self.names)
                    else:
                        with self.assertRaises((self.check["Refusal"], OSError)) as refused:
                            self.check["writer"](self.lean, lib, name, self.names)
                        self.assertEqual(str(refused.exception), str(full) if seal is no_room else f"no certificate writer: {name}")
                self.assertIn(f"the proposer failed: {type(refused.exception).__name__}", self.proposal(lib))
                self.assertEqual(self.programs(lib), {k: v for k, v in alone.items() if k not in bad})
            (self.tools / file).unlink()
            self.assertIn("the proposer stopped with 1", self.proposal(lib))
            self.assertEqual(self.programs(lib), alone)

    def test_two_first_checks_at_once_compile_each_module_once(self) -> None:
        alone, lib = self.alone(), self.fresh()
        (self.tools / "wait-SymValue.lean").touch()
        first = self.start(lib)
        self.until(first, lambda: bool(self.compiled()))
        second = self.start(lib)
        (self.tools / "wait-SymValue.lean").unlink()
        self.assertEqual((first.wait(60), second.wait(60)), (0, 0))
        self.assertEqual(len(self.compiled()), len(set(self.compiled())), self.compiled())
        self.assertEqual(self.programs(lib), alone)

    def test_a_program_that_an_older_version_is_building_is_waited_for(self) -> None:
        """It holds only the lock of that program, in the same cache: the key is about the Lean sources alone."""
        lib = self.fresh()
        cache = lib.parent
        with (cache / "rankhint.lock").open("w") as held:
            fcntl.flock(held, fcntl.LOCK_EX)
            child = self.start(lib)

            def waits() -> bool:
                with (cache / "writer.lock").open("a") as lock:
                    try:
                        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    except BlockingIOError:
                        return True
                return False

            self.until(child, waits)
            self.assertEqual(self.compiled(), [])
            (cache / "rankhint").mkdir()
            (cache / "rankhint/rankhint").write_text("of the older version")
            (cache / "rankhint/seal.json").write_text(json.dumps(self.check["sealed"](cache, cache / "rankhint", "rankhint")))
        self.assertEqual(child.wait(60), 0)
        self.assertEqual(self.programs(lib)["rankhint"], b"of the older version")
        self.assertNotIn("RankHintMain.lean", self.compiled())

    def test_after_a_kill_only_whole_programs_are_there_and_no_object_is_used_again(self) -> None:
        alone, lib = self.alone(), self.fresh()
        (self.tools / "wait-RankSym.lean").touch()
        child = self.start(lib)
        self.until(child, lambda: "RankSym.lean" in self.compiled())
        os.killpg(child.pid, signal.SIGKILL)
        child.wait()
        self.assertEqual(self.programs(lib), {"symhint": alone["symhint"]})
        left = [p for p in lib.parent.rglob("*.[co]")]
        self.assertTrue(left)
        for path in left:
            path.write_text("foreign")
        (self.tools / "wait-RankSym.lean").unlink()
        self.assertIn("the proposer stopped with 1", self.proposal(lib))
        self.assertEqual(self.programs(lib), alone)

    def test_a_changed_program_is_refused_and_only_that_one(self) -> None:
        for name in self.names:
            with self.subTest(name):
                lib = self.fresh(f"changed-{name}")
                self.proposal(lib)
                with self.check["writer"](self.lean, lib, name).open("ab") as program:
                    program.write(b"!")
                for each in self.names:
                    if each != name:
                        self.check["writer"](self.lean, lib, each, self.names)
                with self.assertRaisesRegex(self.check["Refusal"], "stale cache"):
                    self.check["writer"](self.lean, lib, name, self.names)
                self.assertIn("Refusal: stale cache", self.proposal(lib))


class SuffixReplay(unittest.TestCase):
    def test_read_each_suffix_occurrence_once_across_subject_and_join(self) -> None:
        closure = runpy.run_path(str(HERE / "check.py"))["closure"]
        plan = dict(route="whole", states=540, ms=0, steps=True, maps=True, behavior=True,
                    layeredBehavior=False, composed=False, constrained=False, temporal=False,
                    past=False, branching=False, chances=False, confined=False, fair=False,
                    forked=False, unlikely=False, within=[], recalled=[], odds=[], forks=[],
                    keeping=[], holding=["3.0", "3.1", "3.2"], suffixes=[1, 2])
        subject, _, join = closure(plan)
        for i in plan["suffixes"]:
            self.assertEqual((subject + join).count(f"holdingAt% {i}"), 1)


class Imports(unittest.TestCase):
    def test_what_the_proposer_loads_opens_no_file_later(self) -> None:
        """It may open none while it proposes, so a helper that is loaded on its first use stops it."""
        script = """if True:
            import runpy, sys
            prove = runpy.run_path(sys.argv[1])

            def forbid(event: str, args: tuple) -> None:
                if event == "open":
                    raise SystemExit(f"opened {args[0]}")

            sys.addaudithook(forbid)
            print(prove["coverage"]("fairness@3,refines@4:a.spock#main:State::f"))
        """
        found = subprocess.run([sys.executable, "-I", "-B", "-c", script, str(HERE.parent / "v11/prove.py")],
                               capture_output=True, text=True)
        self.assertEqual(found.returncode, 0, found.stderr)
        self.assertTrue(found.stdout.startswith("(.projected [(\"fairness\", 3)]"), found.stdout)


class SlotBatching(unittest.TestCase):
    def test_response_join_imports_all_checked_slices_after_resource_split(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        plan = dict(route="slotsC", depth=4, safe=True, composed=False, steps=True, listedSteps=False,
                    maps=True, past=False, constrained=True, behavior=False, fair=False, temporal=False,
                    branching=False, chances=False, confined=True, responsePieces=True, forked=False,
                    unlikely=False, forks=[], odds=[], holding=[], within=["8.0", "8.1", "8.2"], recalled=[])
        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp)
            (job / "plan.json").write_text(json.dumps(plan))
            inputs: dict[str, bytes] = {}
            refused = set()

            def compile_part(lean: Path, lib: Path, where: Path, name: str, **_: object) -> float:
                text = (where / f"{name}.lean").read_text()
                if 'waiting1 "0001"' in text and text.count("eachslice") > 1:
                    refused.add(name)
                    raise check["Refusal"]("resource limit")
                return 0.5

            with mock.patch.dict(check["prove"].__globals__, compile_module=compile_part):
                check["prove"](Path("lean"), job, job, inputs)
            self.assertTrue(refused, "no multi-slice response module reached the resource split")
            for name in refused:
                self.assertNotIn(f"{name}.lean", inputs)
            # Check a split and an intact sibling independently of how
            # the first response is scheduled alongside the closure.
            for i in (1, 2):
                join = inputs[f"Confine{i}.lean"].decode()
                imports = [line.split()[1] for line in join.splitlines() if line.startswith("import ")]
                self.assertLess(len(imports), 16)
                parts = [inputs[f"{name}.lean"].decode() for name in imports]
                for part in parts:
                    self.assertIn(f"import Confine{i}Data\n", part)
                for path in check["turns"](4):
                    self.assertEqual("".join(parts).count(f'eachslice q{i} u{i} waiting{i} "{path}"'), 1)

    def test_split_keeps_every_slice_and_step_in_the_final_imports(self) -> None:
        self.check_split(temporal=False)

    def test_each_slice_with_a_product_has_a_module_that_the_product_joins(self) -> None:
        self.check_split(temporal=True)

    def check_split(self, temporal: bool) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        verb = "alongslice paired" if temporal else "refineslice listed"
        plan = dict(route="slots", depth=4, states=255, ms=1, safe=True, composed=False,
                    steps=True, listedSteps=True,
                    maps=temporal, past=False, constrained=False, behavior=False, fair=False, temporal=temporal,
                    branching=False, chances=False, confined=False, forked=False, unlikely=False,
                    forks=[], odds=[], holding=["4.0"] if temporal else [], within=[], recalled=[])
        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp)
            (job / "plan.json").write_text(json.dumps(plan))
            inputs: dict[str, bytes] = {}
            refused = set()

            def compile_part(lean: Path, lib: Path, where: Path, name: str, *, charge: None = None) -> float:
                text = (where / f"{name}.lean").read_text()
                if 'slots_0001.json' in text and text.count(verb) > 1:
                    refused.add(name)
                    raise check["Refusal"]("resource limit")
                return 0.5

            with mock.patch.dict(check["prove"].__globals__, compile_module=compile_part, SMALL=2):
                check["prove"](Path("lean"), job, job, inputs)
            imports = [line.split()[1] for line in inputs["Verify.lean"].decode().splitlines()
                       if line.startswith("import Part")]
            # A slice that checks a product has a module of its own. The others share one until a split.
            if temporal:
                self.assertEqual((refused, len(imports)), (set(), 16))
            else:
                self.assertTrue(refused, "no multi-slice module reached the resource split")
                self.assertLess(len(imports), 16)
            for name in refused:
                self.assertNotIn(name, imports)
                self.assertNotIn(f"{name}.lean", inputs)
            if temporal:
                joined = [line.split()[1] for line in inputs["Product0.lean"].decode().splitlines()
                          if line.startswith("import Part")]
                self.assertCountEqual(joined, imports)
                for part in joined:
                    self.assertIn(b"import Product0Data\n", inputs[f"{part}.lean"])
            bodies = "".join(inputs[f"{name}.lean"].decode() for name in imports)
            for path in check["turns"](4):
                self.assertEqual(bodies.count(f'{verb} "slots_{path}.json" "{path}"'), 1)


class AssumptionBatching(unittest.TestCase):
    def test_join_covers_all_leaves_after_a_batch_exhausts_memory(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp)
            (job / "plan.json").write_text(json.dumps(dict(route="assumptions", answers=1, outcome="checked",
                                                          micros=[check["LEAF_MICROS"]] * 9)))
            inputs: dict[str, bytes] = {}
            compiled: dict[str, range] = {}
            exhausted = threading.Event()

            def compile_leaf(lean: Path, lib: Path, where: Path, name: str) -> float:
                if name.startswith("Leaf"):
                    body = (where / f"{name}.lean").read_text()
                    first, last = map(int, body.split("leaves% ")[1].splitlines()[0].split())
                    if first == 0 and last > 1:
                        exhausted.set()
                        raise check["Refusal"]("resource limit")
                    compiled[name] = range(first, last)
                return 0.5

            with mock.patch.dict(check["prove"].__globals__, compile_module=compile_leaf, HEAVY=2):
                check["prove"](Path("lean"), job, job, inputs)
            self.assertTrue(exhausted.is_set(), "no leaf batch reached the memory fallback")
            self.assertLess(len(compiled), 9)
            imports = [line.split()[1] for line in (job / "Verify.lean").read_text().splitlines() if line.startswith("import ")]
            self.assertCountEqual(imports, compiled.keys())
            self.assertCountEqual([i for name in imports for i in compiled[name]], range(9))
            for name in imports:
                self.assertEqual(inputs[f"{name}.lean"], (job / f"{name}.lean").read_bytes())


class LayeredReplay(unittest.TestCase):
    def test_additional_products_use_the_same_closure_parts(self) -> None:
        check = runpy.run_path(str(HERE / "check.py"))
        plan = dict(route="whole", states=540, ms=0, steps=True, maps=True, behavior=True,
                    layeredBehavior=True, composed=False, constrained=False, temporal=False,
                    past=False, branching=False, chances=False, confined=False, fair=False,
                    forked=False, unlikely=False, within=[], recalled=[], odds=[], forks=[], keeping=[])
        _, one, _ = check["closure"](dict(plan, holding=["3.0"]))
        _, two, combined = check["closure"](dict(plan, holding=["3.0", "3.2"]))
        self.assertGreater(len(one), 1)
        self.assertEqual(list(one), list(two))
        self.assertEqual(combined.count("checkedPropertyB"), 2)


class SymbolicBatching(unittest.TestCase):
    def setUp(self) -> None:
        self.check = runpy.run_path(str(HERE / "check.py"))

    def test_writer_limit_reports_only_the_last_announced_obligation(self) -> None:
        # A process can be killed before the writer emits a failure report.
        for stop, cause in [(subprocess.TimeoutExpired("symhint", 1), "CPU seconds"), (MemoryError(), "MB")]:
            for marker in ("", "obligation\tstart at sample.spock byte 20\nobligation\tstep at sample.spock byte 40\n"):
                with self.subTest(cause=cause, marker=marker), tempfile.TemporaryDirectory() as tmp:
                    job = Path(tmp)

                    def interrupt(cmd, seconds, timeout, log, *args):
                        log.write_text(marker + "obligation\tincomplete")
                        raise stop

                    written = self.check["written"]
                    with mock.patch.dict(written.__globals__, writer=lambda *_: Path("symhint"), limited=interrupt):
                        with self.assertRaises(self.check["Refusal"]) as caught:
                            written(Path("lean"), job, job, "symhint", [], {}, "sym.json")
                    message = str(caught.exception)
                    self.assertIn(cause, message)
                    self.assertNotIn("start at", message)
                    self.assertNotIn("incomplete", message)
                    if marker:
                        self.assertIn("last reported obligation: step at sample.spock byte 40", message)
                    else:
                        self.assertTrue(message.endswith(cause), message)
                    self.assertFalse((job / "sym.json").exists())

    def test_coverage_guard_can_record_module_limits(self) -> None:
        observer = runpy.run_path(str(HERE.parents[4] / "ci/coverage_guard/observe.py"))
        processes: list[dict] = []
        with tempfile.TemporaryDirectory() as tmp, mock.patch.dict(sys.modules):
            job = Path(tmp)
            checker = observer["load"](HERE / "check.py")
            observer["watch"](checker, job / "lib", processes, [])
            # The guard serializes all process limits, including any new ones.
            checker.compile_module(Path("/usr/bin/true"), job / "lib", job, "Subject")
        process, = json.loads(json.dumps(processes, sort_keys=True))
        self.assertEqual(process["limits"]["seconds"], checker.JOB_SECONDS)
        self.assertEqual(process["limits"]["memory"], checker.JOB_MEMORY)
        self.assertIn("timeout", process["limits"])

    def test_pack_claims_respects_weight_and_count_caps(self) -> None:
        pack_claims = self.check["pack_claims"]
        claim = self.check["SymbolicClaim"]
        cap = self.check["SYM_PART_NODES"]
        claims = [claim("t", f"t{i}", "true", cap // 2) for i in range(5)]
        batches = pack_claims(claims)
        self.assertEqual([len(b) for b in batches], [2, 2, 1])
        many = [claim("t", f"t{i}", "true", 1) for i in range(self.check["SYM_PART_CLAIMS"] + 3)]
        self.assertEqual([len(b) for b in pack_claims(many)], [self.check["SYM_PART_CLAIMS"], 3])
        # Split part proof failures remain classified as unproved.
        self.assertTrue(self.check["unproved"]({"reason": "Part0a failed"}))
        self.assertTrue(self.check["unproved"]({"reason": "Part12ab failed"}))

    def test_symbolic_preserves_piece_ranges_while_batching_modules(self) -> None:
        symbolic = self.check["symbolic"]
        plan = dict(route="symbolic", composed=False, steps=False, maps=False, past=False,
                    ranking=False, constrained=False, behavior=False, fair=False, temporal=False,
                    branching=False, chances=False, confined=False)
        cert = dict(
            startFrames=[[1], [2]], startFrameParts=[(0, 1), (1, 2)],
            start=[7], startSubs=[], startParts=[(0, (0, [(0, 0)]))],
            step=[0, [[3], [4]], [7], [([0], [[1], [2]]), ([0], [[3], [4]])], [7], []],
            frameParts=[(0, 1), (1, 2)],
            ownParts=[(0, (0, [(0, 0)]))],
            stepParts=[(0, (1, [(0, 1), (1, 2)])), (1, (2, [(0, 1), (1, 2)]))],
            mapParts=[],
        )
        modules, part_claims = symbolic(plan, cert)
        self.assertEqual(list(part_claims), ["Part0"])
        part_text = modules["Part0"][1]
        # Every slice still has its own equation and kernel proof, but neighbouring
        # steps should no longer all start fresh kernel reductions.
        reductions = [decl for decl in part_text.split("theorem ") if "kernel_rfl%" in decl]
        self.assertEqual(part_text.count("kernel_rfl%"), 10)
        self.assertLess(len(reductions), 10)
        frames = [decl for decl in reductions if "decided " in decl]
        self.assertEqual(len(frames), 4, "disjoint frames must release reductions independently")
        for expected in (
            "stepRun context hint step 0 1 0 1 = true",
            "stepRun context hint step 0 1 1 2 = true",
            "stepRun context hint step 1 2 0 1 = true",
            "stepRun context hint step 1 2 1 2 = true",
        ):
            self.assertIn(expected, part_text)

        # Four large fills can keep two heavy reductions live at once.
        # Only pair them when there is a substantial common run to reuse.
        cert["step"][3] = [([0], [[1] * 1200, [2] * 1200])] * 2
        for top, expected_reductions in [([7], 4), ([7] * 1000, 2)]:
            cert["step"][2] = top
            modules, _ = symbolic(plan, cert)
            text = modules["Part0"][1]
            steps = [d for d in text.split("theorem ") if "kernel_rfl%" in d and "stepRun" in d]
            self.assertEqual(len(steps), expected_reductions)
            self.assertEqual(sum(d.count("kernel_rfl%") for d in steps), 4)

        # A single heavy frame has no gap between frames where the driver can cut.
        # Only its proof should change, even when retrying it outside its original batch.
        leaf = [0, 0]
        branch = [1, [0, 1], [leaf] * 300]
        tree = [1, [0, 0], [leaf, leaf, branch, branch]]
        cert["step"][1][1] = [0, 0, 0, [], [], tree, [], False]
        modules, batches = symbolic(plan, cert)
        frames = [c for batch in batches.values() for c in batch if c.name.startswith("frame")]
        self.assertEqual([c.name for c in frames], ["frame0", "frame1"])
        self.assertNotIn("decided_halves", self.check["render_claims"](frames[:1]))
        retry = self.check["render_claims"](frames[1:])
        self.assertIn("decided_halves 3", retry)
        self.assertIn("step.frames 1 2 = true", retry)
        self.assertIn("(decided_join frame0 frame1)", modules["Verify"][1])

    def test_large_reduction_can_split_inside_a_padded_range(self) -> None:
        plan = dict(route="symbolic", composed=False, steps=False, maps=False, past=False,
                    ranking=False, constrained=False, behavior=False, fair=False, temporal=False,
                    branching=False, chances=False, confined=False)
        # All groups end at 20 for the join, but only the first two entries
        # need checking here. A split in the padding would save no work.
        large = [0] * (self.check["SYM_PART_NODES"] // 4)
        cert = dict(
            startFrames=[], startFrameParts=[], start=[7], startSubs=[],
            startParts=[(0, (0, [(0, 0)]))],
            step=[0, [], [7], [([0], [large, large]), ([0], [[1]] * 20)], [7], []],
            frameParts=[], ownParts=[(0, (0, [(0, 0)]))],
            stepParts=[(0, (1, [(0, 20)])), (1, (2, [(0, 20)]))], mapParts=[],
        )
        modules, _ = self.check["symbolic"](plan, cert)
        text = "".join(body for name, (_, body) in modules.items() if name.startswith("Part"))
        for interval in ("0 1 0 1", "0 1 1 20", "1 2 0 20"):
            self.assertEqual(text.count(f"stepRun context hint step {interval} = true := kernel_rfl%"), 1)
        self.assertIn("stepRun_groups (stepRun_parts step0 step1) step2", modules["Verify"][1])

    def three_claims(self, job: Path) -> None:
        plan = dict(route="symbolic", composed=False, steps=False, maps=False, past=False,
                    ranking=False, constrained=False, behavior=False, fair=False, temporal=False,
                    branching=False, chances=False, confined=False)
        cert = dict(
            startFrames=[], startFrameParts=[],
            start=[7], startSubs=[], startParts=[(0, (0, [(0, 0)]))],
            step=[0, [], [7], [([0], [])] * 4, [7], []],
            frameParts=[], ownParts=[(0, (0, [(0, 0)]))],
            stepParts=[(i, (i + 1, [(0, 0)])) for i in range(4)],
            mapParts=[],
        )
        (job / "plan.json").write_text(json.dumps(plan))
        (job / "sym.json").write_text(json.dumps(cert))

    def test_symbolic_build_releases_decoded_certificate_before_compiling(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp)
            self.three_claims(job)
            path = job / "sym.json"
            cert = json.loads(path.read_bytes())
            # One range makes a small module even when there are many frames.
            cert["startFrames"] = [[0]] * 65536
            cert["startFrameParts"] = [[0, len(cert["startFrames"])]]
            path.write_text(json.dumps(cert))
            script = """
from pathlib import Path
import check, sys, tracemalloc

job = Path(sys.argv[1])

def compile_module(*args, **kwargs):
    print(tracemalloc.get_traced_memory()[0])
    return 0.0

check.compile_module = compile_module
tracemalloc.start()
check.prove(Path("lean"), job / "lib", job, {"engine.json": b'{"large": true}'})
"""
            live = subprocess.check_output([sys.executable, "-B", "-c", script, tmp], cwd=HERE)
            self.assertLess(max(map(int, live.splitlines())), path.stat().st_size,
                            "decoded frames remained live during compilation")

    def test_symbolic_replay_reports_the_whole_failed_batch_and_its_model(self) -> None:
        check = self.check
        selected = dict(name=dict(text="bag"), span=dict(lo=120, hi=200))
        graph = dict(entry="sample.spock", files=[dict(path="sample.spock", ast=dict(items=[dict(Model=selected)]))])

        def propose(lean, lib, job, inputs, budget):
            self.three_claims(job)

        for failure, reason in [(check["Refusal"]("Part0 failed"), "Part0 failed"),
                                ("before split half", check["OVERSPENT"]),
                                ("before verification", check["OVERSPENT"]),
                                (subprocess.TimeoutExpired("lean", 1), "resource timeout")]:
            def compile_module(lean, lib, job, name, **kwargs):
                if failure == "before split half" and name == "Part0":
                    raise check["Refusal"]("resource limit")
                if isinstance(failure, str):
                    last = "Part0a" if failure == "before split half" else "Part0"
                    if name == last:
                        kwargs["charge"](check["ATTEMPT_SECONDS"] + 1)
                elif name.startswith("Part0"):
                    raise failure
                return 0.1

            with (self.subTest(failure=str(failure)),
                  mock.patch.dict(check["attempt"].__globals__, HEAVY=1, propose=propose, compile_module=compile_module)):
                result = check["attempt"](Path("lean"), HERE, REQUEST | dict(graph=graph, engine={"large": True}), digest="x")
                self.assertEqual(result["status"], "unverified")
                self.assertNotIn("receipt", result)
                message = result["reason"]
                self.assertTrue(message.startswith("no symbolic proof: " + reason), message)
                if isinstance(failure, subprocess.TimeoutExpired):
                    self.assertIn("Part0aa covers initialization", message)
                    self.assertNotIn("state checks", message)
                elif failure == "before split half":
                    self.assertIn("before Part0b (step)", message)
                    self.assertNotIn("initialization", message)
                elif failure == "before verification":
                    self.assertIn("before Verify (final verification)", message)
                else:
                    self.assertIn("Part0 covers initialization, state checks, step", message)
                self.assertIn("model bag at sample.spock byte 120", message)
                self.assertFalse(check["unproved"](result))

    def replay_at_limit(self, proposal: float, outcomes: dict[str, tuple[int, float]],
                        expected: dict[str, float], proposed: bool = True) -> None:
        """One worker for a deterministic budget. Simulate Lean at the process boundary, including wait4 usage."""
        check = self.check
        killed = threading.Event()
        attempts: list[tuple[str, float]] = []

        def start(cmd: list, *, stdout: BinaryIO, **_: object) -> mock.Mock:
            name = Path(cmd[-1]).stem
            code, cpu = outcomes.get(name, (0, 1.0))
            attempts.append((name, cpu))
            killed.clear()
            if code == 1:
                stdout.write(b"excessive memory consumption")
            return mock.Mock(pid=12345, kill=killed.set)

        def wait4(pid: int, options: int) -> tuple:
            name, cpu = attempts[-1]
            code = outcomes.get(name, (0, 1.0))[0]
            if code == -signal.SIGKILL:
                self.assertTrue(killed.wait(5), "RSS watchdog did not stop the worker")
            usage = mock.Mock(ru_utime=cpu - 0.25, ru_stime=0.25, ru_maxrss=1 << 20)
            return pid, -code if code < 0 else code << 8, usage

        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp)
            self.three_claims(job)
            inputs = {"engine.json": b'{"induction": {}}' if proposed else b'{"large": true}'}
            check["spend"](job, "symhint", dict(cpu_s=proposal, wall_s=proposal, peak_mb=1.0))
            with (mock.patch.dict(check["prove"].__globals__, HEAVY=1, resident=lambda _: check["JOB_MEMORY"] + 1),
                  mock.patch.object(subprocess, "Popen", start), mock.patch.object(os, "wait4", wait4)):
                try:
                    check["prove"](Path("lean"), job / "lib", job, inputs)
                except check["Refusal"] as error:
                    self.assertEqual(str(error), check["PROPOSAL_OVERSPENT" if proposed else "OVERSPENT"])
                else:
                    total = proposal + sum(cpu for _, cpu in attempts)
                    self.fail(f"replay succeeded at {total} CPU seconds: {attempts}, recorded {check['costs'](job)}")
            self.assertCountEqual(attempts, expected.items())
            self.assertFalse({path.stem for path in job.glob("Part*.lean")} - expected.keys(),
                             "emitted another split half after exhausting the budget")
            rows = [json.loads(line) for line in (job / "costs.jsonl").read_text().splitlines()]
            self.assertCountEqual([(row["process"], row["cpu_s"]) for row in rows],
                                  [("symhint", proposal), *expected.items()])

    def test_watchdog_kill_charges_cpu_before_splitting(self) -> None:
        self.replay_at_limit(590, {"Part0": (-signal.SIGKILL, 110), "Part0b": (-signal.SIGKILL, 110)},
                             dict(Subject=1, Bound=1, Part0=110))

    def test_resource_refusal_keeps_the_timeout_charge(self) -> None:
        outcomes = {"Part0": (-signal.SIGXCPU, 120), "Part0b": (1, 15), "Part0ba": (0, 50), "Part0bb": (0, 50)}
        self.replay_at_limit(470, outcomes, dict(Subject=1, Bound=1, Part0=120, Part0a=1, Part0b=15))
        # On the larger budget, the first half itself can exhaust what the timeout left.
        self.replay_at_limit(1678, outcomes, dict(Subject=1, Bound=1, Part0=120, Part0a=1), proposed=False)

    def test_batched_part_splits_on_resource_limit_and_rejects_proof_failure(self) -> None:
        check = self.check
        # Verify splits a multi-theorem Part on resource limit and updates Verify.lean imports.
        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp)
            self.three_claims(job)
            inputs = {"engine.json": b'{"large": true}'}
            seen: list[str] = []

            def fake_compile(lean: Path, lib: Path, where: Path, name: str, **_: object) -> float:
                seen.append(name)
                if name == "Part0":
                    raise check["Refusal"]("resource limit")
                return 0.5

            with mock.patch.dict(check["prove"].__globals__, compile_module=fake_compile):
                check["prove"](Path("lean"), Path(tmp), job, inputs)
            self.assertIn("Part0a", seen)
            self.assertIn("Part0b", seen)
            self.assertNotIn("Part0.lean", inputs)
            # The split falls between step0 and step1. Each half must now prove
            # its own equations without projecting a theorem in the discarded file.
            for part, indices in (("Part0a", [0]), ("Part0b", [1, 2, 3])):
                text = (job / f"{part}.lean").read_bytes()
                self.assertEqual(inputs[f"{part}.lean"], text)
                self.assertEqual(text.count(b"kernel_rfl%"), 3)
                for i in indices:
                    self.assertIn(f"theorem step{i} : stepRun context hint step {i} {i + 1} 0 0".encode(), text)
            verify_text = (job / "Verify.lean").read_text()
            self.assertIn("import Part0a", verify_text)
            self.assertIn("import Part0b", verify_text)
            self.assertNotIn("import Part0\n", verify_text)

        # Negative control: a kernel proof failure on a batched Part must not split or retry.
        with tempfile.TemporaryDirectory() as tmp:
            job = Path(tmp)
            self.three_claims(job)
            inputs = {"engine.json": b'{"large": true}'}
            seen = []

            def fail_proof(lean: Path, lib: Path, where: Path, name: str, **_: object) -> float:
                seen.append(name)
                if name == "Part0":
                    raise check["Refusal"]("Part0 failed")
                return 0.5

            with mock.patch.dict(check["prove"].__globals__, compile_module=fail_proof):
                with self.assertRaisesRegex(check["Refusal"], "Part0 failed"):
                    check["prove"](Path("lean"), Path(tmp), job, inputs)
            self.assertNotIn("Part0a", seen)
            self.assertNotIn("Part0b", seen)


if __name__ == "__main__":
    unittest.main()
