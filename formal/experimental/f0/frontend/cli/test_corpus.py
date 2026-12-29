"""What corpus.py accepts as a decided fair refinement, and as a claim that reads one fairness for everything, covers a
symmetry or proves a ranking. It runs nothing: `just judge-test`."""
import copy
from hashlib import sha256
import itertools
import json
import os
import runpy
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
# corpus.py reads the binary, the output and the workers from the command line when it is loaded.
kept, sys.argv = sys.argv, ["corpus.py", "-", "-", "1"]
corpus = runpy.run_path(str(HERE / "corpus.py"))
sys.argv = kept

RING = ("spock/specs/ewd840.spock", "ring_of_3")
REACH = ("spock/specs/par_reach.spock", "mc")
CLAUSE = dict(index=0, names=[], position=2, strong=False, values=[])


def claim(position: int, spec: str, mapping: str, status: str, omitted: list) -> dict:
    """A replayed claim on which the one request, a fair one, holds, as the CLI prints it."""
    held = dict(index=0, position=position, open=False)
    return dict(
        engine="finite", semantics="v1.1", status=status,
        scope=dict(omitted=omitted, constraints=[], pending=[]),
        refinements=[dict(held, spec=[spec], map=["State", mapping], standing="fair")],
        fair=dict(request="4d" * 32, requests=[dict(held, standing=dict(selected=[CLAUSE]))], fairness=[], vacant=[]))


# The claim of a hosted run of ewd840::ring_of_3. Its properties stay omitted, and with them its fairness.
PROJECTED = claim(9, "spock/specs/sync_termination_detection.spock#main", "as_td", "verified-projected",
                  [["properties", 7], ["fairness", 8]])
# par_reach::mc has no property, so nothing is left out once its request holds.
FULL = claim(11, "spock/specs/reachable.spock#main", "as_reachable", "verified-full", [])


# par_reach::mc if its request failed at a start. A request that fails leaves its fairness omitted.
FAILED = FULL | dict(status="refuted", failure=dict(refinementStart=dict(position=11, index=0)), states=1,
                     scope=dict(omitted=[["fairness", 10]], constraints=[], pending=[]))


class ClauseRefutation(unittest.TestCase):
    def setUp(self) -> None:
        self.result = claim(2, "goal", "view", "refuted", [])
        self.result.update(receipt=dict(statement="FairRefineStatementV11.Claim", request="4d" * 32),
                           failure=dict(fairnessFalse=dict(position=2, index=0, clause=0)), states=1)
        self.result["fair"]["lasso"] = dict(back=None, states=[dict(done=False)])

    def test_one_state_stutter_is_a_clause_counterexample(self) -> None:
        corpus["shaped"](self.result)
        # Shape validation gives no new ledger credit.
        with self.assertRaises(AssertionError):
            corpus["requests"](self.result)

    def test_each_lasso_state_is_an_object_or_a_constructor_name(self) -> None:
        states = self.result["fair"]["lasso"]["states"]
        states[0] = "Idle"
        corpus["shaped"](self.result)
        for state in (None, False, 1, [], ""):
            states[0] = state
            with self.subTest(state=state), self.assertRaisesRegex(AssertionError, "loop"):
                corpus["shaped"](self.result)

    def test_behavior_can_name_a_later_instance_and_an_explicit_loop(self) -> None:
        r = self.result
        r["receipt"]["statement"] = "BehaviorStatementV11.Claim"
        r["behavior"] = dict(r.pop("fair"), views=[], properties=[], lasso=dict(back=0, states=[dict(x=0), dict(x=1)]))
        r["states"] = 2
        r["behavior"]["requests"][0]["standing"]["selected"].append(dict(CLAUSE, index=1))
        r["failure"]["fairnessFalse"]["clause"] = 1
        corpus["shaped"](r)
        r["behavior"]["properties"].append(dict(position=4, index=0, open=False, standing="selected"))
        with self.assertRaises(AssertionError):
            corpus["shaped"](r)

    def test_only_the_named_request_closes(self) -> None:
        r = self.result
        r["failure"]["fairnessFalse"]["index"] = 1
        for block in (r["refinements"], r["fair"]["requests"]):
            block.append(dict(block[0], index=1))
            block[0]["open"] = True
        r["scope"].update(omitted=[["refines", 2]], pending=[[2, ["goal"], ["State", "view"]]])
        corpus["shaped"](r)
        r["scope"]["pending"].clear()
        with self.assertRaises(AssertionError):
            corpus["shaped"](r)
        for block in (r["refinements"], r["fair"]["requests"]):
            block[0]["open"] = False
        r["scope"]["omitted"].clear()
        with self.assertRaises(AssertionError):
            corpus["shaped"](r)

    def test_broken_clause_evidence_cannot_support_a_refutation(self) -> None:
        for update in (dict(index=1), dict(position=3), dict(clause=1), dict(clause=False), dict(clause=-1)):
            bad = copy.deepcopy(self.result)
            bad["failure"]["fairnessFalse"].update(update)
            with self.subTest(update=update), self.assertRaises(AssertionError):
                corpus["shaped"](bad)
        for path, value in [
                (("fair", "request"), "ff" * 32), (("fair", "lasso"), None), (("fair", "lasso", "states"), []),
                (("fair", "lasso", "back"), 0), (("fair", "lasso", "back"), False),
                (("fair", "requests", 0, "standing"), dict(selected=[{}])),
                (("fair", "requests", 0, "open"), True), (("fair", "requests", 0, "index"), False),
                (("refinements", 0, "standing"), "selected"), (("refinements", 0, "position"), 3),
                (("refinements", 0, "open"), True), (("engine",), "induction"), (("states",), 2),
                (("failure",), dict(refinementStep=dict(position=2, index=0)))]:
            bad = copy.deepcopy(self.result)
            part = bad
            for key in path[:-1]:
                part = part[key]
            part[path[-1]] = value
            with self.subTest(path=path, value=value), self.assertRaises(AssertionError):
                corpus["shaped"](bad)


class DeclaredSpec(unittest.TestCase):
    key = ("spock/specs/ewd998.spock", "small_live")

    def setUp(self) -> None:
        digest = "4d" * 32
        self.proof = dict(digest=digest, request=dict(position=12, index=0),
                          spec=["async_termination_detection", "main"], map=["State", "as_td"],
                          fairness=5, goal=dict(position=2, index=0), rankings=13, index=0,
                          rank="rank", helper="system", property=[11, [1, "liveness"]])
        self.result = dict(status="verified-full-constrained", semantics="v1.1", engine="induction",
                           scope=dict(omitted=[], pending=[], constraints=[["constraints", 9]]),
                           receipt=dict(statement="SpecRankStatementV11.Claim", invariants="declared", request=digest),
                           inductive=dict(position=8, names=["type_ok", "inv", "qb"]), spec_rank=self.proof)

    def test_only_matching_declarations_close_the_pending_map(self) -> None:
        corpus["shaped"](self.result)
        corpus["parity"](self.key, self.result)
        row = corpus["CURRENT"][self.key]
        with self.assertRaises(AssertionError):
            corpus["parity"](self.key, self.result, dict(row, exclusions=row["exclusions"] + ",expect@14"))
        for change in (dict(fairness=6), dict(request=dict(position=13, index=0)), dict(map=["State", "other"]),
                       dict(spec=["other", "main"]), dict(property=None), dict(rankings=11)):
            with self.subTest(change=change), self.assertRaises(AssertionError):
                corpus["parity"](self.key, dict(self.result, spec_rank=self.proof | change))

    def test_spec_without_response_uses_the_source_root_and_keeps_constraints(self) -> None:
        key = ("example/spec/sub/child.spock", "child")
        row = dict(outcome="safe", scope="projected", states="4", constraints="constraints@9",
                   exclusions="fairness@5,inductive@8,rankings@13,refines@12:example/spec/lib/time.spock#clock:State::as_td")
        proof = dict(self.proof, property=None, spec=["lib", "time", "clock"])
        result = dict(self.result, spec_rank=proof)
        corpus["parity"](key, result, row)
        with self.assertRaises(AssertionError):
            corpus["parity"](key, result, dict(row, constraints="constraints@10"))

    def test_rank_fields_are_typed_and_distinct(self) -> None:
        for change in (dict(index=False), dict(property=[11, [0, "liveness"]]), dict(helper=""),
                       dict(goal=dict(position=2, index=1)), dict(rank=42), dict(spec=[]), dict(digest="bad")):
            with self.subTest(change=change), self.assertRaises(AssertionError):
                corpus["shaped"](dict(self.result, spec_rank=self.proof | change))


class Continuation(unittest.TestCase):
    key = ("formal/experimental/f0/frontend/cli/continuation.spock", "both")
    row = dict(outcome="safe", scope="projected", exclusions="fairness@2", constraints="-", states="3")

    def setUp(self) -> None:
        self.clauses = [CLAUSE, dict(CLAUSE, index=1, strong=True)]
        self.receipt = dict(request="4d" * 32, statement="SourceStatementV11.Claim")
        self.result = dict(status="verified-full", engine="finite", semantics="v1.1",
                           receipt=self.receipt, continuation=self.clauses)
        self.bind([self.key[0]])

    def bind(self, files: list[str], root: Path = corpus["ROOT"]) -> None:
        sources = [[name, sha256((root / name).read_bytes()).hexdigest()] for name in files]
        evidence = [self.receipt["request"], self.receipt["statement"], self.key[1], sources, self.clauses]
        digest = sha256(json.dumps(evidence, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        self.receipt["continuation"] = dict(files=files, digest=digest)

    def test_only_the_bound_fairness_disappears(self) -> None:
        corpus["shaped"](self.result)
        corpus["parity"](self.key, self.result, self.row)
        extra = dict(self.row, exclusions="fairness@2,expect@4")
        with self.assertRaises(AssertionError):
            corpus["parity"](self.key, self.result, extra)
        projected = dict(self.result, status="verified-projected",
                         scope=dict(omitted=[["expect", 4]], constraints=[], pending=[]))
        corpus["parity"](self.key, projected, extra)

    def test_no_evidence(self) -> None:
        unbound = dict(self.result, receipt={k: v for k, v in self.receipt.items() if k != "continuation"})
        with self.assertRaises(AssertionError):
            corpus["parity"](self.key, unbound, self.row)
        del self.result["continuation"]
        with self.assertRaises(AssertionError):
            corpus["shaped"](self.result)
        del self.receipt["continuation"]
        corpus["shaped"](self.result)
        with self.assertRaises(AssertionError):
            corpus["parity"](self.key, self.result, self.row)

    def test_other_source_model_or_request(self) -> None:
        for key in ((RING[0], self.key[1]), (self.key[0], "trapped")):
            with self.subTest(key=key), self.assertRaises(AssertionError):
                corpus["parity"](key, self.result, self.row)
        self.receipt["request"] = "ab" * 32
        with self.assertRaises(AssertionError):
            corpus["parity"](self.key, self.result, self.row)

    def test_different_occurrence_or_strategy(self) -> None:
        with self.assertRaises(AssertionError):
            corpus["parity"](self.key, self.result, dict(self.row, exclusions="fairness@3"))
        with self.assertRaises(AssertionError):
            corpus["parity"](self.key, dict(self.result, engine="induction"), self.row)

    def test_changed_import(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            with mock.patch.dict(corpus["parity"].__globals__, ROOT=root):
                self.key = ("entry.spock", "both")
                (root / "entry.spock").write_text("use other; model both {}")
                imported = root / "other.spock"
                imported.write_text("struct State { x: Int }")
                self.bind(["entry.spock", "other.spock"], root)
                corpus["parity"](self.key, self.result, self.row)
                imported.write_text("struct State { x: Bool }")
                with self.assertRaises(AssertionError):
                    corpus["parity"](self.key, self.result, self.row)

    def test_changed_clauses(self) -> None:
        for clauses in ([], [CLAUSE], [CLAUSE, dict(CLAUSE, index=1)], self.clauses[::-1]):
            with self.subTest(clauses=clauses), self.assertRaises(AssertionError):
                corpus["parity"](self.key, dict(self.result, continuation=clauses), self.row)

    def test_property_keeps_the_old_rule(self) -> None:
        # Even a matching digest cannot turn a temporal model into a standalone one.
        self.key = ("spock/specs/elevator.spock", "liveness_medium")
        self.clauses[:] = [dict(c, position=8) for c in self.clauses]
        self.bind([self.key[0]])
        projected = dict(self.result, status="verified-projected",
                         scope=dict(omitted=[["properties", 7]], constraints=[], pending=[]))
        with self.assertRaises(AssertionError):
            corpus["parity"](self.key, projected)


class Judging(unittest.TestCase):
    def judge(self, key: tuple[str, str], result: dict, **changed: object) -> None:
        found = copy.deepcopy(result) | changed
        corpus["parity"](key, {k: v for k, v in found.items() if v is not None})

    def rejected(self, **changed: object) -> None:
        with self.assertRaises(AssertionError):
            self.judge(RING, PROJECTED, **changed)

    def fair(self, owed: dict | None = None, **changed: object) -> dict:
        """The evidence of PROJECTED with these changes, and with `owed` changed in its one request."""
        evidence = copy.deepcopy(PROJECTED["fair"]) | changed
        evidence["requests"] = [r | (owed or {}) for r in evidence["requests"]]
        return evidence



class FairRefinement(Judging):
    def test_one_with_its_evidence_is_accepted(self) -> None:
        self.judge(RING, PROJECTED)

    def test_nothing_is_omitted_once_all_of_a_model_without_properties_holds(self) -> None:
        self.judge(REACH, FULL)

    def test_one_without_evidence_is_rejected(self) -> None:
        self.rejected(fair=None)

    def test_a_symbolic_proof_is_no_replay_of_it(self) -> None:
        self.rejected(engine="induction")

    def test_evidence_that_leaves_it_open_is_rejected(self) -> None:
        self.rejected(fair=self.fair(dict(open=True)))

    def test_evidence_of_another_request_is_rejected(self) -> None:
        self.rejected(fair=self.fair(dict(position=8)))

    def test_evidence_without_a_clause_is_rejected(self) -> None:
        self.rejected(fair=self.fair(dict(standing=dict(selected=[]))))

    def test_evidence_of_no_request_of_the_binary_is_rejected(self) -> None:
        self.rejected(fair=self.fair(request=""))

    def test_evidence_of_a_failing_loop_does_not_show_that_it_holds(self) -> None:
        self.rejected(fair=self.fair(lasso=dict(back=0, states=[])))

    def test_a_clause_without_an_instance_keeps_the_fairness_omitted(self) -> None:
        with self.assertRaises(AssertionError):
            self.judge(REACH, FULL, fair=FULL["fair"] | dict(vacant=[dict(position=10, index=0)]))


class Block(Judging):
    """The `fair` block has to describe exactly the claim, in the types that the CLI prints."""

    def test_a_request_that_the_claim_does_not_have_is_rejected(self) -> None:
        extra = dict(position=99, index=0, open=False, standing=dict(selected=[CLAUSE]))
        self.rejected(fair=PROJECTED["fair"] | dict(requests=PROJECTED["fair"]["requests"] + [extra]))

    def test_a_missing_request_is_rejected(self) -> None:
        refinements = PROJECTED["refinements"] + [PROJECTED["refinements"][0] | dict(index=1)]
        with self.assertRaisesRegex(AssertionError, "requests of the claim"):
            corpus["fair_evidence"](PROJECTED | dict(refinements=refinements))

    def test_a_standing_that_is_no_list_of_clauses_is_rejected(self) -> None:
        for standing in (dict(selected=True), dict(selected="x"), dict(selected=[1]),
                         dict(selected=[CLAUSE], unfair="gap")):
            with self.subTest(standing=standing):
                self.rejected(fair=self.fair(dict(standing=standing)))

    def test_open_that_is_no_boolean_is_rejected(self) -> None:
        for said in (0, None, ""):
            with self.subTest(open=said):
                self.rejected(fair=self.fair(dict(open=said)))

    def test_vacant_and_fairness_have_to_be_lists(self) -> None:
        for name in ("vacant", "fairness"):
            for said in (False, None, "", 0):
                with self.subTest(name=name, said=said), self.assertRaises(AssertionError):
                    self.judge(REACH, FULL, fair=FULL["fair"] | {name: said})
            with self.subTest(name=name, said="absent"), self.assertRaises(AssertionError):
                self.judge(REACH, FULL, fair={k: v for k, v in FULL["fair"].items() if k != name})

    def test_a_request_digest_that_is_no_string_is_rejected(self) -> None:
        self.rejected(fair=self.fair(request=None))

    def test_the_digest_has_to_be_that_of_the_properties(self) -> None:
        with self.assertRaisesRegex(AssertionError, "another request"):
            corpus["fair_evidence"](PROJECTED | dict(temporal=dict(request="0" * 64)))


class Failed(Judging):
    def judge_failed(self, **changed: object) -> None:
        self.judge(REACH, FAILED, **changed)

    def test_one_with_its_evidence_keeps_the_fairness_omitted(self) -> None:
        self.judge_failed()

    def test_one_that_drops_the_fairness_is_rejected(self) -> None:
        with self.assertRaises(AssertionError):
            self.judge_failed(scope=FULL["scope"])

    def test_one_without_evidence_is_rejected(self) -> None:
        with self.assertRaises(AssertionError):
            self.judge_failed(fair=None)

    def test_a_symbolic_proof_of_one_is_rejected(self) -> None:
        with self.assertRaises(AssertionError):
            self.judge_failed(engine="induction")


# Every accepted combination, written out apart from corpus.py. The key is the status of the claim, what fails, and the
# standing and `open` of one request. The value is the evidence that it takes, of EVIDENCE below. All else is rejected.
ANY = {"replay with block", "replay", "symbolic"}
REPLAY = {"replay with block", "replay"}
BLOCK = {"replay with block"}
ACCEPTED = {(status, None, standing, said): evidence
            for status in ("verified-full", "verified-full-constrained", "verified-projected")
            for standing, said, evidence in [("selected", False, ANY), ("fair", False, BLOCK), ("fair", True, ANY),
                                             ("unsupported", True, ANY)]}
ACCEPTED |= {("refuted", "this request", "selected", False): REPLAY, ("refuted", "this request", "fair", False): BLOCK}
ACCEPTED |= {("refuted", what, standing, True): REPLAY
             for what in ("another request", "deadlock", "stepFault", "predicateFault", "predicateFalse",
                          "stepPropertyFalse", "stepPropertyFault", "propertyFalse")
             for standing in ("selected", "fair", "unsupported")}

STATUSES = ("verified-full", "verified-full-constrained", "verified-projected", "refuted", "assumptions-checked", "new")
FAILING = (None, "this request", "another request", "deadlock", "stepFault", "predicateFault", "predicateFalse",
           "stepPropertyFalse", "stepPropertyFault", "propertyFalse", "fairnessFalse", "new")
STANDINGS = {"selected": "selected", "fair": "fair", "unsupported": dict(unsupported="gap"), "unasked": "unasked",
             "text": "unsupported", "more": dict(unsupported="gap", selected=[])}
OPEN = (True, False, 0, None)
EVIDENCE = ("replay with block", "replay", "symbolic with block", "symbolic")


def failure(what: str, kind: str = "refinementStep") -> object:
    at = dict(position=3, index=0)
    if what == "this request":
        return {kind: at}
    if what == "another request":
        return {kind: at | dict(index=1)}
    if what in ("deadlock", "stepFault"):
        return what
    return {what: dict(slot=0)}


def combination(status: str, what: str | None, standing: str, said: object, evidence: str, kind: str) -> dict:
    """A claim with one request as given, and, if another request fails, that one beside it."""
    entries = [dict(position=3, index=0, open=said, standing=STANDINGS[standing])]
    if what == "another request":
        entries.append(dict(position=3, index=1, open=False, standing="selected"))
    result = dict(engine="induction" if evidence.startswith("symbolic") else "finite", status=status,
                  refinements=entries)
    if what is not None:
        result["failure"] = failure(what, kind)
    if evidence.endswith("with block"):
        result["fair"] = dict(request="4d" * 32, fairness=[], vacant=[], requests=[
            dict(position=e["position"], index=e["index"], open=e["open"], standing=dict(selected=[CLAUSE]))
            for e in entries])
    return result


class Table(unittest.TestCase):
    """What a claim with requests of `refines` needs, over every combination."""

    def accepted(self, result: dict) -> bool:
        try:
            corpus["requests"](result)
        except AssertionError:
            return False
        return True

    def test_only_the_listed_combinations_are_accepted(self) -> None:
        wrong, seen = [], set()
        for case in itertools.product(STATUSES, FAILING, STANDINGS, OPEN, EVIDENCE,
                                      ("refinementStart", "refinementStep")):
            status, what, standing, said, evidence, kind = case
            # `0 == False`, so the type is part of the key.
            listed = evidence in ACCEPTED.get((status, what, standing, said), ()) and type(said) is bool
            seen |= {(status, what, standing, said)} if listed else set()
            if self.accepted(combination(*case)) != listed:
                wrong.append(case)
        self.assertEqual(seen, set(ACCEPTED), "a row of the table that no case reaches")
        self.assertEqual(wrong[:5], [], f"{len(wrong)} combinations judged wrongly")

    def test_a_refinement_failure_has_to_name_a_request(self) -> None:
        claim = combination("refuted", "this request", "selected", True, "replay", "refinementStep")
        claim["failure"] = dict(refinementStep=dict(position=9, index=0))
        self.assertFalse(self.accepted(claim))

    def test_a_refinement_failure_or_a_block_needs_requests(self) -> None:
        for claim in (dict(status="refuted", engine="finite", failure=failure("this request")),
                      dict(status="verified-full", engine="finite", fair={})):
            with self.subTest(claim=claim):
                self.assertFalse(self.accepted(claim))

    def test_a_model_that_the_ledger_has_no_outcome_for_is_held_to_it_too(self) -> None:
        key = next(k for k in corpus["CURRENT"] if not corpus["expected"](k))
        claim = combination("verified-full", None, "fair", False, "replay", "refinementStep")
        with self.assertRaises(AssertionError):
            corpus["parity"](key, claim)

    def test_a_failed_request_that_is_said_to_be_open_is_rejected(self) -> None:
        open_ = FAILED | dict(engine="induction", scope=dict(
            omitted=[["fairness", 10], ["refines", 11]], constraints=[],
            pending=[[11, FAILED["refinements"][0]["spec"], FAILED["refinements"][0]["map"]]]),
            refinements=[FAILED["refinements"][0] | dict(open=True)])
        for engine, block in itertools.product(("induction", "finite"), (False, True)):
            claim = {k: v for k, v in open_.items() if block or k != "fair"} | dict(engine=engine)
            with self.subTest(engine=engine, block=block), self.assertRaises(AssertionError):
                corpus["parity"](REACH, claim)


SOLO = ("spock/specs/prisoner.spock", "solo")
MUSEUM = ("spock/examples/museum_capacity.spock", "ticketed_entry")
DOOR = ("spock/examples/museum_capacity.spock", "open_door")
EWD998 = ("spock/specs/ewd998.spock", "small_live")

# prisoner::solo: its fairness has binders, so one block has the property and would have the requests.
BEHAVIOR = dict(engine="finite", semantics="v1.1", status="verified-full", behavior=dict(
    request="4d" * 32, properties=[dict(position=5, index=0, standing="selected", open=False)], requests=[],
    fairness=[CLAUSE], vacant=[], views=[]))
# par_reach::mc if one reading of the fairness had decided its request.
READ = {k: v for k, v in FULL.items() if k != "fair"} | dict(
    behavior=FULL["fair"] | dict(properties=[], views=[]))
ORBITS = dict(engine="finite", semantics="v1.1", status="verified-full",
              symmetry=dict(position=6, type="Visitor", states=7))
RANKING = dict(engine="induction", semantics="v1.1", status="verified-projected",
               ranking=dict(position=13, index=1, property="liveness", helper="system", fairness=5, properties=11),
               scope=dict(omitted=[["inductive", 8], ["refines", 12], ["rankings", 13]],
                          constraints=corpus["expected"](EWD998)["constraints"],
                          pending=corpus["expected"](EWD998)["pending"]))


class OneReading(Judging):
    def refused(self, key: tuple[str, str], result: dict, **changed: object) -> None:
        with self.assertRaises(AssertionError):
            self.judge(key, result, **changed)

    def reads(self, **changed: object) -> dict:
        return BEHAVIOR["behavior"] | changed

    def test_checked_inductive_setting_only_covers_its_own_slot(self) -> None:
        listed = dict(position=8, names=["type_ok", "inv", "qb"])
        rest = RANKING["scope"] | dict(omitted=[["refines", 12], ["rankings", 13]])
        self.judge(EWD998, RANKING, inductive=listed, scope=rest)
        self.refused(EWD998, RANKING, scope=rest)
        self.refused(EWD998, RANKING, inductive=listed)
        self.refused(EWD998, RANKING, inductive=listed | dict(position=12), scope=rest)
        self.refused(EWD998, RANKING, inductive=listed, scope=rest | dict(omitted=[]))

    def test_it_closes_the_properties_and_the_fairness(self) -> None:
        self.judge(SOLO, BEHAVIOR)
        self.judge(REACH, READ)

    def test_a_full_claim_without_it_is_rejected(self) -> None:
        self.refused(SOLO, BEHAVIOR, behavior=None)
        self.refused(REACH, READ, behavior=None)

    def test_what_it_leaves_open_is_not_full(self) -> None:
        [entry] = BEHAVIOR["behavior"]["properties"]
        self.refused(SOLO, BEHAVIOR, behavior=self.reads(properties=[entry | dict(open=True)]))
        self.refused(SOLO, BEHAVIOR, behavior=self.reads(properties=[entry, entry | dict(index=1, open=True)]))
        self.refused(SOLO, BEHAVIOR, behavior=self.reads(vacant=[dict(position=6, index=0)]))
        self.refused(REACH, READ, behavior=READ["behavior"] | dict(vacant=[dict(position=10, index=0)]))

    def test_it_has_to_describe_the_claim(self) -> None:
        [entry] = BEHAVIOR["behavior"]["properties"]
        self.refused(SOLO, BEHAVIOR, engine="induction")
        self.refused(SOLO, BEHAVIOR, behavior=self.reads(properties=[entry | dict(position=4)]))
        self.refused(SOLO, BEHAVIOR, behavior=self.reads(properties=[entry | dict(standing="reduced")]))
        self.refused(SOLO, BEHAVIOR, behavior=self.reads(request=""))
        self.refused(SOLO, BEHAVIOR, behavior=self.reads(requests=[dict(position=9, index=0, open=False)]))
        self.refused(SOLO, BEHAVIOR, behavior=self.reads(lasso=dict(states=[dict(n=0)], back=None)))
        self.refused(REACH, READ, fair=FULL["fair"])

    def test_a_property_fails_only_with_its_lasso(self) -> None:
        lasso = dict(states=[dict(n=0), dict(n=1)], back=0)
        failed = BEHAVIOR | dict(status="refuted", states=2, failure=dict(propertyFalse=dict(position=5, index=0)),
                                 scope=dict(omitted=[], constraints=[], pending=[]))
        self.judge(SOLO, failed, behavior=self.reads(lasso=lasso))
        self.refused(SOLO, failed)
        self.refused(SOLO, failed, behavior=self.reads(lasso=lasso | dict(states=[dict(n=0)])))
        self.refused(SOLO, failed, behavior=self.reads(lasso=lasso | dict(states=[dict(n=0), None])))
        self.refused(SOLO, failed, behavior=self.reads(lasso=lasso),
                     failure=dict(propertyFalse=dict(position=5, index=1)))


LEASED = ("spock/examples/lease_deadline.spock", "two_changes")
UNSIGNED = ("spock/examples/signed_release.spock", "unsigned_release")
DUE = dict(position=2, index=0, standing=dict(unsupported="temporal formula at 857"), asks=dict(within=2), open=False)
# A deadline that holds, and a property of the past that fails. `expect` is no evidence, so it stays open.
DEADLINE = dict(engine="finite", semantics="v1.1", status="verified-full",
                past=dict(request="4d" * 32, properties=[DUE]))
MISSED = dict(engine="finite", semantics="v1.1", status="refuted", states=3, failure=dict(propertyFalse=dict(position=3, index=0)),
              scope=dict(omitted=[["expect", 4]], constraints=[], pending=[]),
              past=dict(request="4d" * 32, lasso=dict(states=[dict(n=i) for i in range(3)], back=None),
                        properties=[DUE | dict(position=3, asks="past")]))


class Remembered(Judging):
    """Only a full proof of past properties can use history induction."""

    def refused(self, key: tuple[str, str], result: dict, **changed: object) -> None:
        with self.assertRaises(AssertionError):
            self.judge(key, result, **changed)

    def test_it_closes_the_properties(self) -> None:
        self.judge(LEASED, DEADLINE)
        self.judge(UNSIGNED, MISSED)

    def test_deadlines_and_refutations_still_need_finite_replay(self) -> None:
        self.refused(LEASED, DEADLINE, engine="induction")
        self.refused(UNSIGNED, MISSED, engine="induction")

    def test_history_induction_covers_every_past_property_and_no_other_duty(self) -> None:
        receipt = dict(request="4d" * 32, statement="PastStatementV11.Claim", invariants="proposed")
        entries = [dict(DUE, position=3, index=i, asks="past") for i in range(4)]
        past = dict(request=receipt["request"], properties=entries)
        steps = dict(position=0, names=[])
        full = dict(DEADLINE, engine="induction", receipt=receipt, past=past, step_properties=steps)
        row = dict(outcome="safe", scope="projected", exclusions="step_properties@0,properties@3",
                   constraints="-", states="32768")
        key = ("wide_history.spock", "switch_history")

        def check(result: dict) -> None:
            corpus["shaped"](result)
            corpus["parity"](key, result, row)

        check(full)
        changed = 10 ** 63
        for edit in [dict(engine="finite"), dict(receipt={k: v for k, v in receipt.items() if k != "invariants"}),
                     dict(receipt=dict(receipt, invariants="declared")), dict(engine_comparison="not-compared"),
                     dict(receipt=dict(receipt, request=changed), past=dict(past, request=changed)),
                     dict(past=dict(past, request="0" * 64)), dict(past=dict(past, properties=[])),
                     dict(step_properties=dict(steps, names=["steady"])),
                     dict(status="verified-projected", scope=dict(omitted=[["properties", 3]], pending=[], constraints=[]))]:
            with self.subTest(edit=edit), self.assertRaises(AssertionError):
                check(full | edit)
        for edit in [dict(open=True), dict(open=0), dict(asks=dict(within=2)), dict(asks=None, standing="selected"),
                     dict(index=2), dict(position=4)]:
            with self.subTest(edit=edit), self.assertRaises(AssertionError):
                check(dict(full, past=dict(past, properties=[*entries[:-1], entries[-1] | edit])))
        with self.assertRaises(AssertionError):
            corpus["parity"](key, full, dict(row, exclusions=row["exclusions"] + ",fairness@4"))

    def test_changing_a_finite_past_receipt_to_induction_is_not_a_proof(self) -> None:
        receipt = dict(request="4d" * 32, statement="PastStatementV11.Claim")
        finite = dict(DEADLINE, receipt=receipt, past=dict(DEADLINE["past"], properties=[dict(DUE, asks="past")]))
        corpus["shaped"](finite)
        with self.assertRaises(AssertionError):
            corpus["shaped"](dict(finite, engine="induction"))

    def test_a_full_claim_without_it_is_rejected(self) -> None:
        self.refused(LEASED, DEADLINE, past=None)

    def test_each_property_has_the_standing_of_its_reader(self) -> None:
        for entry in (dict(open=True), dict(asks=None), dict(asks="future"), dict(asks=dict(within="2")),
                      dict(standing="selected"), dict(asks=None, standing="selected")):
            with self.subTest(entry=entry):
                self.refused(LEASED, DEADLINE, past=DEADLINE["past"] | dict(properties=[DUE | entry]))

    def test_an_open_one_beside_it_is_not_full(self) -> None:
        both = DEADLINE["past"] | dict(properties=[DUE, DUE | dict(index=1, open=True)])
        self.refused(LEASED, DEADLINE, past=both)
        self.judge(LEASED, DEADLINE, past=both, status="verified-projected",
                   scope=dict(omitted=[["properties", 2]], constraints=[], pending=[]))

    def test_only_a_proof_by_induction_says_whose_invariants_it_stands_on(self) -> None:
        receipt = dict(request="4d" * 32, statement="SourceStatementV11.Claim")
        read = lambda engine, **more: corpus["statement"](dict(engine=engine, receipt=receipt | more),  # noqa: E731
                                                          "SourceStatementV11.Claim")
        for whose in ("proposed", "declared"):
            self.assertEqual(read("induction", invariants=whose), receipt["request"])
        for engine, more in [("finite", dict(invariants="declared")), ("induction", dict(invariants="hinted")),
                             ("induction", dict(hint="x"))]:
            with self.subTest(engine=engine, more=more), self.assertRaises(AssertionError):
                read(engine, **more)

    def test_it_has_the_receipt_and_the_parts_of_its_statement(self) -> None:
        receipt = dict(request="4d" * 32, statement="PastStatementV11.Claim")
        for claim in (DEADLINE, MISSED):
            corpus["shaped"](claim | dict(receipt=receipt))
            for edit in (dict(receipt=dict(receipt, statement="TemporalStatementV11.Claim")),
                         dict(receipt=dict(receipt, request="0" * 64)), dict(temporal=claim["past"]), dict(engine="symbolic")):
                with self.subTest(edit=edit), self.assertRaises(AssertionError):
                    corpus["shaped"](claim | dict(receipt=receipt) | edit)

    def test_a_failure_comes_with_its_behavior(self) -> None:
        self.refused(UNSIGNED, MISSED, past={k: v for k, v in MISSED["past"].items() if k != "lasso"})
        self.refused(UNSIGNED, MISSED, states=4)
        self.refused(UNSIGNED, MISSED, scope=dict(omitted=[], constraints=[], pending=[]))


ROUTES = "spock/examples/recovery_routes.spock"
WAITS, STUCK = (ROUTES, "can_wait_forever"), (ROUTES, "recovery_not_inevitable")
FORK = dict(position=2, index=0, standing=dict(unsupported="temporal operator at 885"), asks="branching", open=False)
# One of branching time that holds, and one that fails in a model of three states, with a run of two.
FORKED = dict(engine="finite", semantics="v1.1", status="verified-full",
              branching=dict(request="4d" * 32, properties=[FORK]))
RUN = dict(run=dict(states=[dict(route="PrimaryDown"), dict(route="StandbySync")], back=0))
AVOIDED = dict(engine="finite", semantics="v1.1", status="refuted", states=3, failure=dict(propertyFalse=dict(position=2, index=0)),
               scope=dict(omitted=[["expect", 3]], constraints=[], pending=[]),
               branching=dict(request="4d" * 32, failing=RUN, properties=[FORK]))


class Forked(Judging):
    """A claim about branching time. The proof lists every state, also for a property that fails."""

    def refused(self, key: tuple[str, str], result: dict, **changed: object) -> None:
        with self.assertRaises(AssertionError):
            self.judge(key, result, **changed)

    def says(self, **changed: object) -> dict:
        return AVOIDED["branching"] | changed

    def test_it_closes_the_properties(self) -> None:
        self.judge(WAITS, FORKED)
        self.judge(STUCK, AVOIDED)

    def test_it_is_finite(self) -> None:
        self.refused(WAITS, FORKED, engine="induction")
        self.refused(STUCK, AVOIDED, engine="induction")

    def test_a_full_claim_without_it_is_rejected(self) -> None:
        self.refused(WAITS, FORKED, branching=None)

    def test_each_property_has_the_standing_of_its_reader(self) -> None:
        for entry in (dict(open=True), dict(asks=None), dict(asks="past"), dict(asks=dict(within=2)), dict(asks="fair"),
                      dict(standing="selected"), dict(asks=None, standing="selected")):
            with self.subTest(entry=entry):
                self.refused(WAITS, FORKED, branching=FORKED["branching"] | dict(properties=[FORK | entry]))

    def test_the_claim_about_the_past_has_none(self) -> None:
        self.refused(WAITS, FORKED, branching=None, past=FORKED["branching"])

    def test_an_open_one_beside_it_is_not_full(self) -> None:
        both = FORKED["branching"] | dict(properties=[FORK, FORK | dict(index=1, asks=None, open=True)])
        self.refused(WAITS, FORKED, branching=both)
        self.judge(WAITS, FORKED, branching=both, status="verified-projected",
                   scope=dict(omitted=[["properties", 2]], constraints=[], pending=[]))

    def test_a_failure_comes_with_what_shows_it(self) -> None:
        start = RUN["run"]["states"][0]
        for failing in (dict(start=start), dict(path=[start])):
            self.judge(STUCK, AVOIDED, branching=self.says(failing=failing))
        for failing in (None, {}, dict(path=[]), dict(lasso=RUN["run"]), dict(start=start, path=[start]),
                        dict(run=dict(states=[], back=None)), dict(run=RUN["run"] | dict(back=2)), dict(run=[start])):
            with self.subTest(failing=failing):
                self.refused(STUCK, AVOIDED, branching=self.says(failing=failing))
        self.refused(STUCK, AVOIDED, branching=self.says(lasso=RUN["run"]))
        self.refused(WAITS, FORKED, branching=FORKED["branching"] | dict(failing=RUN))

    def test_every_request_holds_beside_a_failure(self) -> None:
        # Elsewhere a failure leaves the other requests open. This one is in a model whose every state the proof has.
        request = dict(position=1, index=0, spec=["main"], map=["State", "as_main"], standing="selected", open=False)
        corpus["requests"](AVOIDED | dict(refinements=[request]))
        with self.assertRaises(AssertionError):
            corpus["requests"](AVOIDED | dict(refinements=[request | dict(open=True)]))

    def test_a_failure_counts_the_states_of_the_model(self) -> None:
        self.refused(STUCK, AVOIDED, states=2)
        self.refused(STUCK, AVOIDED, scope=dict(omitted=[], constraints=[], pending=[]))
        self.refused(STUCK, AVOIDED, failure=dict(propertyFalse=dict(position=2, index=1)))

    def test_it_has_the_receipt_and_the_parts_of_its_statement(self) -> None:
        receipt = dict(request="4d" * 32, statement="BranchStatementV11.Claim")
        for claim in (FORKED, AVOIDED):
            corpus["shaped"](claim | dict(receipt=receipt))
            for edit in (dict(receipt=dict(receipt, statement="PastStatementV11.Claim")),
                         dict(receipt=dict(receipt, request="0" * 64)), dict(past=claim["branching"]),
                         dict(temporal=claim["branching"]), dict(engine="symbolic")):
                with self.subTest(edit=edit), self.assertRaises(AssertionError):
                    corpus["shaped"](claim | dict(receipt=receipt) | edit)


COIN, REFUSED = ("spock/examples/retry_delivery.spock", "fair_coin"), ("spock/examples/retry_delivery.spock", "scheduler_can_refuse")
CHANCE = dict(position=3, index=0, standing=dict(unsupported="temporal operator at 769"), asks="almost-surely", open=False)
# One about chances that holds, and one that fails, with the start where it does.
LIKELY = dict(engine="finite", semantics="v1.1", status="verified-full", chances=dict(request="4d" * 32, properties=[CHANCE]))
WAITING = dict(start=dict(delivered=False))
UNLIKELY = dict(engine="finite", semantics="v1.1", status="refuted", states=2,
                failure=dict(propertyFalse=dict(position=3, index=0)),
                scope=dict(omitted=[["expect", 4]], constraints=[], pending=[]),
                chances=dict(request="4d" * 32, failing=WAITING, properties=[CHANCE]))


class Chances(Forked):
    """A claim about chances. The proof lists every state here too, and only a start shows a failure."""

    def says(self, **changed: object) -> dict:
        return UNLIKELY["chances"] | changed

    def test_it_closes_the_properties(self) -> None:
        self.judge(COIN, LIKELY)
        self.judge(REFUSED, UNLIKELY)

    def test_it_is_finite(self) -> None:
        self.refused(COIN, LIKELY, engine="induction")
        self.refused(REFUSED, UNLIKELY, engine="induction")

    def test_a_full_claim_without_it_is_rejected(self) -> None:
        self.refused(COIN, LIKELY, chances=None)

    def test_each_property_has_the_standing_of_its_reader(self) -> None:
        for asks in ("positively-all", "positively-exists"):
            self.judge(COIN, LIKELY, chances=LIKELY["chances"] | dict(properties=[CHANCE | dict(asks=asks)]))
        for entry in (dict(open=True), dict(asks=None), dict(asks="past"), dict(asks="branching"), dict(asks=dict(within=2)),
                      dict(asks="surely"), dict(standing="selected"), dict(asks=None, standing="selected")):
            with self.subTest(entry=entry):
                self.refused(COIN, LIKELY, chances=LIKELY["chances"] | dict(properties=[CHANCE | entry]))

    def test_the_claim_about_the_past_has_none(self) -> None:
        for other in ("past", "branching", "temporal"):
            self.refused(COIN, LIKELY, chances=None, **{other: LIKELY["chances"]})

    def test_an_open_one_beside_it_is_not_full(self) -> None:
        both = LIKELY["chances"] | dict(properties=[CHANCE, CHANCE | dict(index=1, open=True)])
        scope = dict(omitted=[["properties", 3]], constraints=[], pending=[])
        self.refused(COIN, LIKELY, chances=both)
        self.judge(COIN, LIKELY, chances=both, status="verified-projected", scope=scope)
        # No other kind of property is beside it.
        for asks in (None, "branching"):
            mixed = LIKELY["chances"] | dict(properties=[CHANCE, CHANCE | dict(index=1, open=True, asks=asks)])
            self.refused(COIN, LIKELY, chances=mixed, status="verified-projected", scope=scope)

    def test_a_failure_comes_with_what_shows_it(self) -> None:
        state = WAITING["start"]
        for failing in (None, {}, dict(path=[state]), dict(run=dict(states=[state], back=None)), dict(start=[state])):
            with self.subTest(failing=failing):
                self.refused(REFUSED, UNLIKELY, chances=self.says(failing=failing))
        self.refused(REFUSED, UNLIKELY, chances=self.says(lasso=dict(states=[state], back=None)))
        self.refused(COIN, LIKELY, chances=LIKELY["chances"] | dict(failing=WAITING))

    def test_every_request_holds_beside_a_failure(self) -> None:
        request = dict(position=1, index=0, spec=["main"], map=["State", "as_main"], standing="selected", open=False)
        corpus["requests"](UNLIKELY | dict(refinements=[request]))
        with self.assertRaises(AssertionError):
            corpus["requests"](UNLIKELY | dict(refinements=[request | dict(open=True)]))

    def test_a_failure_counts_the_states_of_the_model(self) -> None:
        self.refused(REFUSED, UNLIKELY, states=1)
        self.refused(REFUSED, UNLIKELY, scope=dict(omitted=[], constraints=[], pending=[]))
        self.refused(REFUSED, UNLIKELY, failure=dict(propertyFalse=dict(position=3, index=1)))

    def test_it_has_the_receipt_and_the_parts_of_its_statement(self) -> None:
        receipt = dict(request="4d" * 32, statement="ProbStatementV11.Claim")
        for claim in (LIKELY, UNLIKELY):
            corpus["shaped"](claim | dict(receipt=receipt))
            for edit in (dict(receipt=dict(receipt, statement="BranchStatementV11.Claim")),
                         dict(receipt=dict(receipt, request="0" * 64)), dict(branching=claim["chances"]),
                         dict(temporal=claim["chances"]), dict(engine="symbolic")):
                with self.subTest(edit=edit), self.assertRaises(AssertionError):
                    corpus["shaped"](claim | dict(receipt=receipt) | edit)


STUTTERING = ("spock/specs/replicated_log.spock", "stuttering")
WITHIN = dict(position=6, index=0, standing=dict(selected=["live"]), open=False)
# replicated_log::stuttering, which fails on a behavior within its constraint, and what it would be if it held.
LIMITS = dict(omitted=[], constraints=[["constraints", 5]], pending=[])
CONFINED = dict(engine="finite", semantics="v1.1", status="refuted", states=2, scope=LIMITS,
                failure=dict(propertyFalse=dict(position=6, index=0)),
                confined=dict(request="4d" * 32, properties=[WITHIN], lasso=dict(states=[dict(n=0), dict(n=1)], back=None)))
KEPT = dict(engine="finite", semantics="v1.1", status="verified-full-constrained", scope=LIMITS,
            confined=dict(request="4d" * 32, properties=[WITHIN]))


class Confined(Judging):
    """A claim that decides a property of a model with constraints. It lists the states that they admit."""

    def refused(self, result: dict, **changed: object) -> None:
        with self.assertRaises(AssertionError):
            self.judge(STUTTERING, result, **changed)

    def said(self, claim: dict, **changed: object) -> dict:
        return {k: v for k, v in (claim["confined"] | changed).items() if v is not None}

    def test_it_closes_the_properties(self) -> None:
        self.judge(STUTTERING, CONFINED)
        self.judge(STUTTERING, KEPT)

    def test_it_is_finite_and_never_full_without_that_word(self) -> None:
        for claim in (CONFINED, KEPT):
            self.refused(claim, engine="induction")
            self.refused(claim, scope=dict(LIMITS, constraints=[]))
        self.refused(KEPT, status="verified-full")
        self.refused(KEPT, confined=None)

    def test_an_open_one_beside_it_is_projected(self) -> None:
        both = self.said(KEPT, properties=[WITHIN, WITHIN | dict(index=1, open=True)])
        self.refused(KEPT, confined=both)
        self.judge(STUTTERING, KEPT, confined=both, status="verified-projected",
                   scope=dict(LIMITS, omitted=[["properties", 6]]))

    def test_each_property_says_what_its_parts_are_about(self) -> None:
        for standing in ("selected", dict(selected=[]), dict(selected=["past"]), dict(unsupported="temporal formula"), "free"):
            with self.subTest(standing=standing):
                self.refused(KEPT, confined=self.said(KEPT, properties=[WITHIN | dict(standing=standing)]))

    def test_a_failure_has_a_behavior_or_a_trace(self) -> None:
        left = WITHIN | dict(standing=dict(selected=["invariant"]))
        self.judge(STUTTERING, CONFINED, confined=self.said(CONFINED, properties=[left], lasso=None, trace=[0, 1]))
        self.refused(CONFINED, confined=self.said(CONFINED, lasso=None))
        self.refused(CONFINED, confined=self.said(CONFINED, lasso=None, trace=[0, 1]))
        self.refused(CONFINED, confined=self.said(CONFINED, properties=[left], trace=[0, 1]))
        self.refused(CONFINED, confined=self.said(CONFINED, properties=[left], lasso=None, trace=[0]))
        self.refused(CONFINED, states=3)
        self.refused(KEPT, confined=self.said(KEPT, trace=[0, 1]))
        self.refused(KEPT, confined=self.said(KEPT, lasso=dict(states=[dict(n=0)], back=None)))

    def test_it_has_the_receipt_and_the_parts_of_its_statement(self) -> None:
        receipt = dict(request="4d" * 32, statement="ConfinedStatementV11.Claim")
        for claim in (CONFINED, KEPT):
            corpus["shaped"](claim | dict(receipt=receipt))
            for edit in (dict(receipt=dict(receipt, statement="TemporalStatementV11.Claim")),
                         dict(receipt=dict(receipt, request="0" * 64)), dict(temporal=claim["confined"]),
                         dict(past=claim["confined"])):
                with self.subTest(edit=edit), self.assertRaises(AssertionError):
                    corpus["shaped"](claim | dict(receipt=receipt) | edit)


class ConditionalRecurrence(unittest.TestCase):
    def claim(self, premise="witnessed") -> dict:
        result = copy.deepcopy(KEPT)
        proof = dict(position=6, index=0, condition="each-guard-eventually-always", premise=premise)
        result["conditional_recurrence"] = proof
        result["receipt"] = dict(statement="RecurrenceStatementV11.Claim", request=result["confined"]["request"],
                                 conditional_recurrence=proof.copy())
        return result

    def test_receipt_requires_integer_coordinates(self) -> None:
        for field, value in (("index", False), ("index", 0.0), ("position", 6.0)):
            result = self.claim()
            result["receipt"]["conditional_recurrence"][field] = value
            with self.subTest(field=field, value=value), self.assertRaises(AssertionError):
                corpus["shaped"](result)

    def test_premises_and_reordered_receipt(self) -> None:
        for premise in ("witnessed", "impossible", "unknown"):
            result = self.claim(premise)
            corpus["shaped"](result)
            result["receipt"]["conditional_recurrence"] = dict(reversed(result["conditional_recurrence"].items()))
            with self.subTest(premise=premise):
                corpus["shaped"](result)

    def test_open_sibling_keeps_the_closed_occurrence(self) -> None:
        result = self.claim("unknown")
        result["status"] = "verified-projected"
        result["scope"]["omitted"] = [["properties", 6]]
        result["confined"]["properties"].append(dict(position=6, index=1, open=True,
                                                     standing=dict(unsupported="outside this implication")))
        corpus["shaped"](result)
        result["receipt"]["conditional_recurrence"]["index"] = 1
        with self.assertRaises(AssertionError):
            corpus["shaped"](result)

    def test_stale_request_or_different_closed_occurrence(self) -> None:
        result = self.claim()
        result["receipt"]["request"] = "ab" * 32
        with self.assertRaises(AssertionError):
            corpus["shaped"](result)
        for change in (dict(index=1), dict(position=7), dict(index=False), dict(position=6.0), dict(open=0)):
            result = self.claim()
            result["confined"]["properties"][0].update(change)
            with self.subTest(change=change), self.assertRaises(AssertionError):
                corpus["shaped"](result)


class Symmetry(Judging):
    def refused(self, key: tuple[str, str], result: dict, **changed: object) -> None:
        with self.assertRaises(AssertionError):
            self.judge(key, result, **changed)

    def test_a_proof_counts_every_state_of_the_ledger(self) -> None:
        self.judge(MUSEUM, ORBITS)
        self.refused(MUSEUM, ORBITS, symmetry=None)
        self.refused(MUSEUM, ORBITS, symmetry=dict(position=6, type="Visitor", states=3))
        self.refused(MUSEUM, ORBITS, symmetry=dict(position=6, type="Visitor"))
        self.refused(MUSEUM, ORBITS, symmetry=dict(position=5, type="Visitor", states=7))
        self.refused(MUSEUM, ORBITS, step_properties=dict(position=3, names=[]))

    def test_a_counterexample_counts_its_trace_alone(self) -> None:
        scope = dict(omitted=[["expect", 7]], constraints=[], pending=[])
        failed = ORBITS | dict(status="refuted", failure=dict(predicateFalse=dict(slot=0)), states=4, scope=scope,
                               symmetry=dict(position=6, type="Visitor"))
        self.judge(DOOR, failed)
        self.refused(DOOR, failed, states=3)
        self.refused(DOOR, failed, symmetry=dict(position=6, type="Visitor", states=4))
        self.refused(DOOR, failed, scope=scope | dict(omitted=[]))


class Ranking(Judging):
    def refused(self, **changed: object) -> None:
        with self.assertRaises(AssertionError):
            self.judge(EWD998, RANKING, **changed)

    def test_it_is_projected_and_leaves_the_rest_open(self) -> None:
        self.judge(EWD998, RANKING)
        self.refused(ranking=None)
        self.refused(status="verified-full", scope=None)
        self.refused(status="verified-full-constrained")
        self.refused(engine="finite")
        omitted = RANKING["scope"]["omitted"]
        for kept_ in (omitted[1:], [omitted[0], omitted[2]], [["fairness", 5], *omitted]):
            with self.subTest(omitted=kept_):
                self.refused(scope=RANKING["scope"] | dict(omitted=kept_))


class ProjectedRanking(unittest.TestCase):
    def setUp(self) -> None:
        self.key = ("ranking_eventually.spock", "decreasing")
        digest = "ab" * 32
        selection = dict(model=self.key[1], fairness=3, properties=4, property_index=0, position=5, index=0,
                         property="finishes", eventuality="done", rank="distance", helper="advance")
        proof = dict(request=digest, selection=selection, statement="RankingStatementV11.Eventually.Certified")
        receipt = dict(statement="SourceStatementV11.Claim", request=digest, projected_rank=copy.deepcopy(proof))
        scope = dict(omitted=[["fairness", 3], ["properties", 4], ["rankings", 5]], constraints=[], pending=[])
        self.result = dict(status="verified-projected", semantics="v1.1", engine="finite",
                           receipt=receipt, scope=scope, projected_rank=proof)
        self.want = dict(copy.deepcopy(scope), failure=None)

    def test_neither_outcome_closes_any_omission(self) -> None:
        for outcome in ("Certified", "Failed"):
            with self.subTest(outcome=outcome):
                for owner in (self.result, self.result["receipt"]):
                    owner["projected_rank"]["statement"] = f"RankingStatementV11.Eventually.{outcome}"
                corpus["projected_rank"](self.result, self.result["receipt"])
                self.assertEqual(corpus["widened"](self.key, copy.deepcopy(self.want), self.result), self.want)

    def test_projection_cannot_claim_more_or_carry_extra_fields(self) -> None:
        receipt = self.result["receipt"]
        for change in (dict(status="verified-full"), dict(status="verified-full-constrained"),
                       dict(temporal={}), dict(ranking={}), dict(grade={}), dict(engine_comparison="not-compared"),
                       dict(extra=True), dict(receipt=dict(receipt, extra=True))):
            result = self.result | change
            with self.subTest(change=change), self.assertRaises(AssertionError):
                corpus["projected_rank"](result, result["receipt"])

    def test_rank_must_match_the_receipt(self) -> None:
        self.result["projected_rank"]["selection"]["rank"] = "other"
        with self.assertRaises(AssertionError):
            corpus["projected_rank"](self.result, self.result["receipt"])

    def test_result_cannot_drop_the_ranking_omission(self) -> None:
        self.result["scope"]["omitted"].pop()
        with self.assertRaises(AssertionError):
            corpus["projected_rank"](self.result, self.result["receipt"])

    def test_model_and_scope_must_match_the_ledger(self) -> None:
        with self.assertRaises(AssertionError):
            corpus["widened"]((self.key[0], "other"), self.want, self.result)
        for change in (dict(omitted=self.want["omitted"][:-1]), dict(constraints=[["constraints", 6]]),
                       dict(pending=[1])):
            with self.subTest(change=change), self.assertRaises(AssertionError):
                corpus["widened"](self.key, self.want | change, self.result)


def binary_reply(home: Path, stdout: str) -> Path:
    binary = home / "spock"
    binary.write_text(f"#!{sys.executable}\nprint({stdout!r})\n")
    binary.chmod(0o755)
    return binary


class CorpusIntake(unittest.TestCase):
    def setUp(self) -> None:
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.home = Path(directory.name)
        self.result = PROJECTED | dict(receipt=dict(statement="FairRefineStatementV11.Claim",
                                                    request=PROJECTED["fair"]["request"]))
        self.record = dict(result=self.result, model=RING[1], profile=corpus["PROFILE"], unsigned=True, experimental=True)
        self.row = dict(result=self.result, model=RING[1], entry=RING[0], ms=3)

    def invoke(self, stdout: str) -> dict:
        with mock.patch.dict(corpus["invoke"].__globals__, BINARY=binary_reply(self.home, stdout)):
            return corpus["invoke"](RING, self.home, "hosted")

    def read_run(self, line: str) -> dict:
        (self.home / "hosted.jsonl").write_text(line + "\n")
        with mock.patch.dict(corpus["read_run"].__globals__, OUT=self.home):
            return corpus["read_run"]("hosted", {RING})[RING]

    def test_hosted_claim_round_trips_with_reordered_keys(self) -> None:
        row = self.invoke(json.dumps(self.record))
        self.assertEqual(row["result"], self.result)
        self.assertEqual(self.read_run(json.dumps(row, sort_keys=True)), row)

    def test_repeated_fields_cannot_hide_another_reading(self) -> None:
        fields = (("model", "other"), ("status", "refuted"), ("omitted", []), ("request", "00" * 32), ("open", False))
        for read, data in ((self.invoke, self.record), (self.read_run, self.row)):
            raw = json.dumps(data)
            for field, first in fields:
                key = f'"{field}":'
                repeated = raw.replace(key, f"{key} {json.dumps(first)}, {key}", 1)
                with self.subTest(read=read.__name__, field=field), self.assertRaises(ValueError):
                    read(repeated)

    def test_two_rows_for_one_identity_are_still_rejected(self) -> None:
        line = json.dumps(self.row)
        with self.assertRaises(AssertionError):
            self.read_run(line + "\n" + line)

    def test_nonfinite_numbers_inside_a_clause_are_rejected(self) -> None:
        for read, data in ((self.invoke, self.record), (self.read_run, self.row)):
            for number in ("NaN", "Infinity", "-Infinity", "1e400"):
                raw = json.dumps(data).replace('"values": []', f'"values": [{number}]')
                with self.subTest(read=read.__name__, number=number), self.assertRaises(ValueError):
                    read(raw)

    def test_profile_flags_require_literal_true(self) -> None:
        for flag in ("experimental", "unsigned"):
            for value in (1, 1.0, 0, False):
                with self.subTest(flag=flag, value=value), self.assertRaises(AssertionError):
                    self.invoke(json.dumps(self.record | {flag: value}))

    def test_stock_assumptions_reject_conflicting_outcomes(self) -> None:
        raw = '{"outcome":{"kind":"error","kind":"ok"},"trace":[]}'
        with mock.patch.dict(corpus["stock"].__globals__, BINARY=binary_reply(self.home, raw)):
            with self.assertRaises(ValueError):
                corpus["stock"](("meaning.spock", "divided"), Assumptions.CLAIM)

    def test_stock_judge_rejects_nonfinite_trace_data_even_with_known_count(self) -> None:
        key = ("example.spock", "example")
        current = {key: dict(outcome="safe", scope="full", exclusions="-", constraints="-", states="3")}
        raw = '{"outcome":{"kind":"ok"},"distinct":3,"trace":[{"state":NaN}]}'
        with mock.patch.dict(corpus["stock"].__globals__, BINARY=binary_reply(self.home, raw), CURRENT=current):
            with self.assertRaises(ValueError):
                corpus["stock"](key, InductionComparison.CLAIM)


class StockProperty(unittest.TestCase):
    def compare(self, key: tuple[str, str], result: dict, states: list[dict],
                kind: str = "property", **loop: object) -> str:
        reply = dict(outcome=dict(kind=kind, name="State::fails"), trace=[dict(state=s) for s in states], **loop)
        with tempfile.TemporaryDirectory() as tmp:
            binary = binary_reply(Path(tmp), json.dumps(reply))
            with mock.patch.dict(corpus["stock_property"].__globals__, BINARY=binary):
                return corpus["stock_property"](key, result)

    def confined(self, **evidence: object) -> dict:
        block = CONFINED["confined"] | evidence
        receipt = dict(statement="ConfinedStatementV11.Claim", request=block["request"])
        result = CONFINED | dict(confined=block, receipt=receipt)
        corpus["shaped"](result)
        return result

    def branching(self, failing: dict) -> dict:
        block = AVOIDED["branching"] | dict(failing=failing)
        receipt = dict(statement="BranchStatementV11.Claim", request=block["request"])
        result = AVOIDED | dict(branching=block, receipt=receipt)
        corpus["shaped"](result)
        return result

    def test_lasso_requires_the_exact_integer_back_edge_and_length(self) -> None:
        states = CONFINED["confined"]["lasso"]["states"]
        result = self.confined(lasso=dict(states=states, back=0))
        self.assertEqual(self.compare(STUTTERING, result, states, back_to=0), "agrees on the property")
        self.assertEqual(self.compare(STUTTERING, result, states[:1], kind="invariant"), "agrees on the property")
        for back in (False, 0.0, 1):
            with self.subTest(back=back), self.assertRaises(AssertionError):
                self.compare(STUTTERING, result, states, back_to=back)
        with self.assertRaises(AssertionError):
            self.compare(STUTTERING, result, states[:1], back_to=0)

    def test_implicit_stutter_returns_to_the_last_state(self) -> None:
        result = self.confined()
        states = result["confined"]["lasso"]["states"]
        self.assertEqual(self.compare(STUTTERING, result, states, back_to=1), "agrees on the property")
        with self.assertRaises(AssertionError):
            self.compare(STUTTERING, result, states, back_to=0)

    def test_confined_state_failure_has_no_loop(self) -> None:
        states = [dict(n=0), dict(n=1)]
        entry = WITHIN | dict(standing=dict(selected=["invariant"]))
        result = self.confined(properties=[entry], lasso=None, trace=states)
        self.assertEqual(self.compare(STUTTERING, result, states[:1]), "agrees on the property")
        with self.assertRaises(AssertionError):
            self.compare(STUTTERING, result, states, back_to=0)

    def test_branching_loop_indexes_the_ordinary_trace(self) -> None:
        result = self.branching(RUN)
        states = RUN["run"]["states"]
        self.assertEqual(self.compare(STUCK, result, states, back_to=0), "agrees on the property")
        self.assertEqual(self.compare(STUCK, result, states[:1]), "agrees on the property")
        # With an alternative self-loop, the ordinary witness can close at a different state.
        other = [states[0], dict(route="Waiting")]
        self.assertEqual(self.compare(("routes.spock", "two_cycles"), result, other, back_to=1), "agrees on the property")
        for back in (-1, 2, False, True, 0.0, None):
            with self.subTest(back=back), self.assertRaises(AssertionError):
                self.compare(STUCK, result, states, back_to=back)
        with self.assertRaises(AssertionError):
            self.compare(STUCK, result, states[:1], back_to=1)

    def test_branching_starts_and_paths_have_no_loop(self) -> None:
        states = RUN["run"]["states"][:1]
        for failing in (dict(start=states[0]), dict(path=states)):
            result = self.branching(failing)
            self.assertEqual(self.compare(STUCK, result, states), "agrees on the property")
            with self.subTest(failing=failing), self.assertRaises(AssertionError):
                self.compare(STUCK, result, states, back_to=0)

    def test_fair_reach_refutes_a_start_without_a_loop(self) -> None:
        key = ("ci/language_pairs/last/continuation.spock", "extendible_bad")
        proof = dict(property=dict(position=4, index=0), bound="unbounded", strong=[False],
                     settings=[["fairness", 2], ["properties", 4]], holds=False)
        receipt = dict(statement="FairReachStatementV11.Claim", request="4d" * 32, fair_reach=copy.deepcopy(proof))
        result = dict(status="refuted", engine="induction", semantics="v1.1", states=1, fair_reach=proof,
                      failure=dict(propertyFalse=proof["property"]), receipt=receipt,
                      scope=dict(omitted=[], constraints=[], pending=[]))
        corpus["shaped"](result)
        self.assertEqual(self.compare(key, result, [dict(n=0)]), "agrees on the property")
        with self.assertRaises(AssertionError):
            self.compare(key, result, [dict(n=0)], back_to=0)


class InductionComparison(unittest.TestCase):
    CLAIM = dict(status="verified-full", engine="induction", semantics="v1.1",
                 receipt=dict(invariants="proposed", request="4d" * 32, statement="SourceStatementV11.Claim"))

    def compare(self, row: dict | None, kind: str = "ok", **changed: object) -> str:
        """Run the ordinary comparison with a binary that reports three states."""
        key = ("example.spock", "example")
        result = self.CLAIM | changed
        current = {} if row is None else {key: row}
        with tempfile.TemporaryDirectory() as tmp:
            reply = json.dumps(dict(outcome=dict(kind=kind), distinct=3, trace=[]))
            binary = binary_reply(Path(tmp), reply)
            with mock.patch.dict(corpus["stock"].__globals__, BINARY=binary, CURRENT=current):
                corpus["shaped"](result)
                corpus["parity"](key, result)
                return corpus["stock"](key, result)

    def test_first_proof_is_compared_without_counting_it(self) -> None:
        for row in (dict(outcome="loaded", states=">2"), dict(outcome="refused"), None):
            with self.subTest(row):
                self.assertEqual(self.compare(row), "agrees, no ledger verdict (not counted)")

    def test_only_an_omitted_property_can_fail(self) -> None:
        row = dict(outcome="loaded")
        with self.assertRaisesRegex(AssertionError, "DISAGREES"):
            self.compare(row, "property")
        scope = dict(omitted=[["fairness", 5], ["properties", 6]], constraints=[], pending=[])
        self.assertEqual(self.compare(row, "property", status="verified-projected", scope=scope),
                         "agrees, excluded setting fails, no ledger verdict (not counted)")

    def test_ledger_state_count_still_has_to_match(self) -> None:
        row = dict(outcome="safe", scope="full", exclusions="-", constraints="-", states="4")
        with self.assertRaisesRegex(AssertionError, "DISAGREES"):
            self.compare(row)


class Assumptions(unittest.TestCase):
    """A claim about no state, from the output of the binary for controls/float/meaning.spock."""
    CLAIM = dict(status="assumptions-checked", semantics="v1.1", assumptions=[dict(index=0, name="quotient", position=0)],
                 omitted=[], receipt=dict(request="4d" * 32, statement="AssumeStatementV11.Claim"))

    def read(self, **changed: object) -> dict:
        """What `invoke` makes of a binary that prints this result."""
        result = {k: v for k, v in (self.CLAIM | changed).items() if v is not None}
        with tempfile.TemporaryDirectory() as tmp:
            printed = json.dumps(dict(experimental=True, unsigned=True, profile=corpus["PROFILE"], model="divided",
                                      result=result))
            with mock.patch.dict(corpus["invoke"].__globals__, BINARY=binary_reply(Path(tmp), printed)):
                return corpus["invoke"](("meaning.spock", "divided"), Path(tmp), "cold")["result"]

    def test_one_is_read_with_its_receipt(self) -> None:
        self.assertEqual(self.read(), self.CLAIM)

    def test_one_with_another_part_or_receipt_is_rejected(self) -> None:
        for changed in [dict(receipt=None), dict(receipt=dict(self.CLAIM["receipt"], statement="SourceStatementV11.Claim")),
                        dict(symmetry=dict(position=0, type="T", states=1)), dict(engine="finite")]:
            with self.subTest(changed), self.assertRaises(AssertionError):
                self.read(**changed)


# What each way of failing takes, written out apart from corpus.py: the part of the claim that has to carry it. None
# needs no part. A claim that fails in no way says nothing under "failure". Anything else is rejected.
NEEDS = {
    "deadlock": None, "stepFault": None, "predicateFalse": None, "predicateFault": None,
    "stepPropertyFalse": "step_properties", "stepPropertyFault": "step_properties",
    "propertyFalse": "temporal", "refinementStep": "refinements",
}
AT = dict(position=3, index=0)
SAID = {name: name for name in ("deadlock", "stepFault")} | {
    name: {name: dict(slot=0)} for name in ("predicateFalse", "predicateFault", "stepPropertyFalse",
                                            "stepPropertyFault")} | {
    name: {name: AT} for name in ("propertyFalse", "refinementStep")}
# Ways of saying that something fails that are none of these.
NOT_SAID = [None, {}, "bogus", [], "predicateFalse", dict(fairnessFalse=AT), dict(predicateFalse={}),
            dict(predicateFalse=dict(slot=-1)), dict(predicateFalse=dict(slot=True)),
            dict(stepPropertyFalse=dict(slot=999)), dict(propertyFalse=dict(position=3, index=1)),
            dict(predicateFalse=dict(slot=0), propertyFalse=AT), dict(stepPropertyFalse=dict(slot=0), bogus=1)]
PARTS = ("step_properties", "temporal", "refinements")


def carried(part: str, failed: str | None) -> object:
    """A part as it is beside this failure. A request stays open where something else fails."""
    if part == "step_properties":
        return dict(position=1, names=["kept"])
    if part == "temporal":
        held = dict(AT, open=False, standing="selected")
        return dict(request="4d" * 32, properties=[held]) | (
            dict(lasso=dict(back=0, states=[{}])) if failed == "propertyFalse" else {})
    return [dict(AT, open=failed is not None and not failed.startswith("refinement"), standing="selected")]


class ClosureEvidence(unittest.TestCase):
    def setUp(self) -> None:
        self.result = dict(status="verified-full", engine="finite", semantics="v1.1",
                           receipt=dict(statement="ComposeStatementV11.Claim", request="4d" * 32),
                           generics=dict(copies=[], idle=[]))

    def test_closures_without_generic_functions_explain_composition(self) -> None:
        bad = dict(status="refuted", states=2, failure=dict(predicateFalse=dict(slot=0)),
                   scope=dict(omitted=[], constraints=[], pending=[]))
        for verdict in ({}, bad):
            for names in (["Fn?0", "apply?0"], ["Fn?0", "Fn?1", "apply?0", "apply?1", "fold?0"]):
                with self.subTest(verdict=verdict, names=names):
                    corpus["shaped"](self.result | verdict | dict(generics=dict(copies=[], idle=[], generated=names)))

    def test_empty_or_inconsistent_specialization_is_not_evidence(self) -> None:
        empty = self.result["generics"]
        for part in (empty, dict(empty, generated=[]), dict(empty, generated=["apply?0"]),
                     dict(empty, generated=["Fn?0", "apply?1"]), dict(empty, generated=["Fn?0", "apply?0", "fold?1"]),
                     dict(empty, generated=["Fn?0", "apply?0"], idle=["unused"]),
                     dict(empty, generated=[True]), dict(empty, generated=["Fn?0", "apply?0"], other=[])):
            with self.subTest(part=part), self.assertRaises(AssertionError):
                corpus["shaped"](dict(self.result, generics=part))
        for part in (dict(empty, idle=["unused"]), dict(empty, copies=[dict(function="id", name="id<Int>")])):
            corpus["shaped"](dict(self.result, generics=part))


class ExpectationOmissions(unittest.TestCase):
    def setUp(self) -> None:
        self.reason = {"test-expectation": "ok"}
        self.one = dict(setting=["expect", 1], reason=self.reason)
        self.scope = dict(omitted=[["expect", 1]], constraints=[], pending=[])
        self.result = dict(status="verified-projected", semantics="v1.1", engine="finite",
                           receipt=dict(request="4d" * 32, statement="SourceStatementV11.Claim"),
                           scope=self.scope, omissions=[self.one])

    def test_bare_expectations_explain_a_projection_or_refutation(self) -> None:
        for word in ("empty_init", "ok", "deadlock"):
            one = dict(self.one, reason={"test-expectation": word})
            for outcome in ({}, dict(status="refuted", states=2, failure=dict(predicateFalse=dict(slot=0)))):
                with self.subTest(word=word, outcome=outcome):
                    corpus["shaped"](dict(self.result, **outcome, omissions=[one]))
        # A named expectation has no reason. Other omitted settings need no explanation either.
        corpus["shaped"]({k: v for k, v in self.result.items() if k != "omissions"})
        corpus["shaped"](dict(self.result, scope=dict(self.scope, omitted=[["expect", 1], ["log", 2]])))

    def test_only_one_exact_explanation_at_the_listed_position(self) -> None:
        for bad in (None, [], [self.one, self.one], self.one, [{}], [dict(self.one, extra=True)],
                    [dict(self.one, setting=["log", 1])], [dict(self.one, setting=["expect", True])],
                    [dict(self.one, setting=["expect", 2])], [dict(self.one, reason={"test-expectation": "invariant"})],
                    [dict(self.one, reason=dict(self.reason, extra=True))]):
            with self.subTest(bad=bad), self.assertRaises(AssertionError):
                corpus["shaped"](dict(self.result, omissions=bad))
        for omitted in ([], [["log", 1]], [["expect", True]], [["expect", 1], ["expect", 2]],
                        [["expect", 1], ["log", 1]]):
            with self.subTest(omitted=omitted), self.assertRaises(AssertionError):
                corpus["shaped"](dict(self.result, scope=dict(self.scope, omitted=omitted)))

    def test_explanation_cannot_replace_evidence_or_accompany_a_full_claim(self) -> None:
        full = {k: v for k, v in self.result.items() if k != "scope"}
        for bad in (dict(full, status="verified-full"), dict(self.result, status="verified-full-constrained"),
                    dict(self.result, status="refuted", states=2), dict(self.result, signed=True),
                    dict(Assumptions.CLAIM, omissions=[self.one])):
            with self.subTest(bad=bad), self.assertRaises(AssertionError):
                corpus["shaped"](bad)

    def test_conditional_recurrence_cannot_carry_the_wrapper(self) -> None:
        proof = dict(condition="each-guard-eventually-always", premise="unknown", position=2, index=0)
        receipt = dict(self.result["receipt"], statement="RecurrenceStatementV11.Claim", conditional_recurrence=proof)
        entry = dict(position=2, index=0, open=False, standing=dict(selected=["live"]))
        result = dict(self.result, receipt=receipt, conditional_recurrence=proof,
                      confined=dict(request=receipt["request"], properties=[entry]))
        with self.assertRaises(AssertionError):
            corpus["shaped"](result)
        del result["omissions"]
        corpus["shaped"](result)


class Evidence(unittest.TestCase):
    """Which claims `parity` accepts of a model that the ledger has no outcome for, so nothing else judges it."""

    def test_a_temporal_quotient_is_still_finite_replay(self) -> None:
        receipt = dict(statement="TemporalStatementV11.Claim", request="4d" * 32)
        proof = dict(status="verified-full", semantics="v1.1", engine="finite", receipt=receipt,
                     temporal=carried("temporal", None))
        corpus["shaped"](proof)
        with self.assertRaises(AssertionError):
            corpus["shaped"](dict(proof, engine="induction", receipt=dict(receipt, invariants="proposed")))

    def test_missing_engine_answer_is_a_notice_and_never_evidence(self) -> None:
        result = dict(status="verified-full", engine="induction", semantics="v1.1", engine_comparison="not-compared")
        receipt = dict(request="4d" * 32, statement="SourceStatementV11.Claim")
        corpus["shaped"](dict(result, receipt=receipt))
        for bad in (result, dict(result, receipt=receipt, engine_comparison="agrees"),
                    dict(result, receipt=receipt, engine_comparison=None),
                    dict(result, receipt=receipt, status="refuted")):
            with self.subTest(bad=bad), self.assertRaises(AssertionError):
                corpus["shaped"](bad)

    def test_only_a_failure_with_the_part_that_carries_it_is_accepted(self) -> None:
        key = next(k for k in corpus["CURRENT"] if not corpus["expected"](k))
        failures = [(None, None)] + [(name, said) for name, said in SAID.items()] + [("bogus", x) for x in NOT_SAID]
        wrong = []
        for status, (name, said), size, engine, states in itertools.product(
                ("verified-full", "verified-projected", "refuted", "new"), failures, range(4),
                ("finite", "induction"), (1, 0, None)):
            for parts in itertools.combinations(PARTS, size):
                result = dict(engine=engine, status=status) | {p: carried(p, name) for p in parts}
                if status == "refuted" or name is not None:
                    result["failure"] = said
                if states is not None:
                    result["states"] = states
                # A refinement failure decides a request, and a request without one needs no replay.
                need = NEEDS.get(name)
                listed = (status.startswith("verified") and name is None and "failure" not in result
                          and ("temporal" not in parts or engine == "finite")
                          or status == "refuted" and name in NEEDS and engine == "finite" and states == 1
                          and (need is None or need in parts))
                try:
                    corpus["parity"](key, result)
                    accepted = True
                except AssertionError:
                    accepted = False
                if accepted != listed:
                    wrong.append((status, said, parts, engine, states, accepted))
        self.assertEqual(wrong[:5], [], f"{len(wrong)} combinations judged wrongly")


class Progress(unittest.TestCase):
    def test_all_properties_or_no_progress_receipt(self) -> None:
        receipt = dict(statement="ProgressStatementV11.Claim", request="4d" * 32, invariants="proposed")
        progress = dict(request=receipt["request"], properties=2, strong=[True, False])
        full = dict(status="verified-full", semantics="v1.1", engine="induction", receipt=receipt, progress=progress)
        row = dict(outcome="safe", scope="projected", exclusions="fairness@2,properties@3", constraints="-", states="15")
        key = ("service.spock", "line")
        corpus["shaped"](full)
        corpus["parity"](key, full, row)
        for bad in [dict(full, engine="finite"), dict(full, receipt=dict(receipt, statement="TemporalStatementV11.Claim")),
                    *(dict(full, progress=dict(progress, **edit)) for edit in
                      [dict(request="00" * 32), dict(properties=0), dict(properties=True), dict(strong=[]), dict(strong=[1])])]:
            with self.assertRaises(AssertionError):
                corpus["shaped"](bad)
        for other in [dict(row, constraints="constraints@4"), dict(row, exclusions=row["exclusions"] + ",hidden@5")]:
            with self.assertRaises(AssertionError):
                corpus["parity"](key, full, other)


class TraceDeclarations(unittest.TestCase):
    def test_full_model_still_needs_the_matching_declaration_only_receipt(self) -> None:
        trace = dict(evidence="declaration only", log=dict(position=4, names=["decode"]),
                     hidden=None, inputs=dict(position=2, names=[]), environment=dict(position=3, names=[]),
                     owners=[["State::send", "system"]])
        receipt = dict(statement="SourceStatementV11.Claim", request="4d" * 32, trace=trace)
        result = dict(status="verified-full", engine="finite", semantics="v1.1", receipt=receipt, trace=trace)
        corpus["shaped"](result)
        for changed in (dict(trace, evidence="replayed"), dict(trace, log=dict(position=4, names=[])),
                        dict(trace, inputs=None), dict(trace, owners=[["State::send", "unknown"]])):
            with self.subTest(changed=changed), self.assertRaises(AssertionError):
                corpus["shaped"](dict(result, trace=changed, receipt=dict(receipt, trace=changed)))
        with self.assertRaises(AssertionError):
            corpus["shaped"](dict(result, trace=dict(trace, log=dict(position=4, names=["other"]))))
        want = dict(omitted=[["inputs", 2], ["environment", 3], ["log", 4], ["rankings", 5]],
                    constraints=[], failure=None, pending=[])
        remaining = corpus["widened"](("trace.spock", "model"), want, result)
        self.assertEqual(remaining["omitted"], [["rankings", 5]])
        self.assertEqual(remaining["status"], "verified-projected")


class Shapes(unittest.TestCase):
    """Rust and Python use the same contract, checked against compiled Report.Statement.shape in CI."""

    def test_the_parts_of_each_statement_match_the_contract(self) -> None:
        contract = json.loads((HERE.parent / "review_v11/contract.json").read_text())["statements"]
        listed = {name: ([sorted(group) for group in row["parts"]["needs"]], sorted(row["parts"]["may"]))
                  for name, row in contract.items()}
        # A claim about assumptions has no states and no parts, and `shaped` judges it apart.
        here = {name: ([sorted(group) for group in needs], sorted(may))
                for name, (needs, may) in (corpus["SHAPES"] | {"AssumeStatementV11.Claim": ([], [])}).items()}
        self.assertEqual(here, listed)


class ExcludedSuccessor(unittest.TestCase):
    def test_boundary_evidence_binds_the_whole_trace_and_the_first_failing_invariant(self) -> None:
        proof = dict(constraints=[["constraints", 2]], invariant=0, trace=[dict(n=n) for n in range(4)])
        result = dict(status="refuted-at-excluded-successor", engine="finite", semantics="v1.1",
                      scope=dict(constraints=proof["constraints"], omitted=[], pending=[]),
                      failure=dict(excludedInvariant=dict(index=0)), states=4,
                      excluded_successor=proof, receipt=dict(request="ab" * 32,
                      statement="ExcludedStatementV11.Claim", excluded_successor=copy.deepcopy(proof)))
        corpus["shaped"](result)
        for change in [dict(status="refuted"), dict(states=3), dict(failure=dict(predicateFalse=dict(slot=0))),
                       dict(scope=dict(constraints=[], omitted=[], pending=[])),
                       dict(excluded_successor=dict(proof, invariant=1)),
                       dict(excluded_successor=dict(proof, trace=[dict(n=0)] * 4)),
                       dict(receipt=dict(result["receipt"], statement="SourceStatementV11.Claim"))]:
            with self.subTest(change=change), self.assertRaises(AssertionError):
                corpus["shaped"](dict(result, **change))


class Optimized(unittest.TestCase):
    def test_the_module_does_not_load_without_assertions(self) -> None:
        load = "import runpy, sys; sys.path.insert(0, '.'); sys.argv = ['corpus.py', '-', '-', '1']; " \
               "runpy.run_path('corpus.py')"
        for optimize, fails in (("", False), ("1", True), ("2", True)):
            done = subprocess.run([sys.executable, "-B", "-c", load], cwd=HERE, capture_output=True,
                                  env=dict(os.environ, PYTHONOPTIMIZE=optimize))
            self.assertEqual(done.returncode != 0, fails, (optimize, done.stderr))


if __name__ == "__main__":
    unittest.main()
