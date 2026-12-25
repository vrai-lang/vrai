"""What corpus.py accepts as a decided fair refinement. It runs nothing: `just judge-test`."""
import copy
import runpy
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


class FairRefinement(unittest.TestCase):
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


if __name__ == "__main__":
    unittest.main()
