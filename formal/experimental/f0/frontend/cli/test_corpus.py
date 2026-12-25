"""What corpus.py accepts as a decided fair refinement. It runs nothing: `just judge-test`."""
import copy
import itertools
import os
import runpy
import subprocess
import sys
import unittest
from pathlib import Path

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
