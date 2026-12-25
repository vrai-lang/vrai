"""How corpus.py compares a claim with the ledgers, on results of the shapes that the binary gives. `just corpus-test`.

The ledger rows are the real ones. No binary and no Lean runs here, so this says nothing of what the CLI proves.
"""
import copy
import sys
import unittest
from pathlib import Path
from unittest import mock

HERE = Path(__file__).resolve().parent
with mock.patch.object(sys, "argv", ["corpus.py", "/bin/false", str(HERE), "1"]):
    import corpus

SPECS, EXAMPLES = "spock/specs/", "spock/examples/"
SOLO = (SPECS + "prisoner.spock", "solo")
MUSEUM = (EXAMPLES + "museum_capacity.spock", "ticketed_entry")
DOOR = (EXAMPLES + "museum_capacity.spock", "open_door")
RING = (SPECS + "ewd998.spock", "small_live")
# A model whose one request has a spec with a fairness of its own, and which has no properties.
CHAN = (SPECS + "allocator_implementation.spock", "three_clients")


def result(status: str, **more: object) -> dict:
    return dict(status=status, engine="finite", semantics="v1.1", **more)


def behaves(**more: object) -> dict:
    said = dict(request="0", properties=[dict(position=5, index=0, standing="selected", open=False)], requests=[],
                fairness=[], vacant=[], views=[])
    return result("verified-full", behavior=said | more)


def ranks(**more: object) -> dict:
    scope = dict(omitted=[["inductive", 8], ["refines", 12], ["rankings", 13]], constraints=corpus.expected(RING)["constraints"],
                 pending=corpus.expected(RING)["pending"])
    ranking = dict(position=13, index=1, property="liveness", helper="system", fairness=5, properties=11)
    return result("verified-projected", scope=scope, ranking=ranking) | dict(engine="induction") | more


class Parity(unittest.TestCase):
    def refused(self, key: tuple[str, str], claim: dict) -> None:
        with self.assertRaises((AssertionError, KeyError)):
            corpus.parity(key, claim)

    def test_a_behavior_claim_closes_the_properties_and_the_fairness(self) -> None:
        corpus.parity(SOLO, behaves())
        # Without its evidence, with an entry left open or with a clause for nothing it is not full.
        self.refused(SOLO, result("verified-full"))
        self.refused(SOLO, behaves(properties=[dict(position=5, index=0, standing="selected", open=True)]))
        self.refused(SOLO, behaves(vacant=[dict(position=6, index=0)]))
        self.refused(SOLO, behaves(properties=[dict(position=6, index=0, standing="selected", open=False)]))
        self.refused(SOLO, behaves(lasso=dict(states=[0], back=None)))

    def test_a_property_fails_only_with_its_lasso(self) -> None:
        claim = result("refuted", scope=dict(omitted=[], constraints=[], pending=[]), states=2,
                       failure=dict(propertyFalse=dict(position=5, index=0)),
                       behavior=behaves()["behavior"] | dict(lasso=dict(states=[0, 1], back=0)))
        corpus.parity(SOLO, claim)
        short = copy.deepcopy(claim)
        short["behavior"]["lasso"]["states"].pop()
        self.refused(SOLO, short)
        bare = copy.deepcopy(claim)
        del bare["behavior"]["lasso"]
        self.refused(SOLO, bare)

    def test_a_symmetry_claim_counts_every_state(self) -> None:
        corpus.parity(MUSEUM, result("verified-full", symmetry=dict(position=6, type="Visitor", states=7)))
        self.refused(MUSEUM, result("verified-full", symmetry=dict(position=6, type="Visitor", states=3)))
        self.refused(MUSEUM, result("verified-full", symmetry=dict(position=6, type="Visitor")))
        self.refused(MUSEUM, result("verified-full", symmetry=dict(position=5, type="Visitor", states=7)))
        self.refused(MUSEUM, result("verified-full"))

    def test_a_counterexample_may_cover_the_symmetry_and_counts_its_trace(self) -> None:
        scope = dict(omitted=[["expect", 7]], constraints=[], pending=[])
        claim = result("refuted", scope=scope, symmetry=dict(position=6, type="Visitor"), states=4,
                       failure=dict(predicateFalse=dict(slot=0)))
        corpus.parity(DOOR, claim)
        self.refused(DOOR, claim | dict(states=3))
        self.refused(DOOR, claim | dict(scope=scope | dict(omitted=[])))

    def test_a_ranking_is_projected_and_leaves_the_rest_open(self) -> None:
        corpus.parity(RING, ranks())
        self.refused(RING, {k: v for k, v in ranks(status="verified-full").items() if k != "scope"})
        self.refused(RING, ranks(engine="finite"))
        for lost in range(2):
            claim = ranks()
            del claim["scope"]["omitted"][lost]
            self.refused(RING, claim)
        claim = ranks()
        claim["scope"]["omitted"].insert(0, ["fairness", 5])
        self.refused(RING, claim)

    def test_a_fair_request_is_closed_only_by_a_claim_about_its_clauses(self) -> None:
        want = corpus.expected(CHAN)
        [[position, spec, mapping]] = want["pending"]
        entry = dict(position=position, index=0, spec=spec, map=mapping, standing="fair", open=False)
        said = dict(position=position, index=0, standing=dict(selected=[{}]), open=False)
        claim = dict(refinements=[entry], fair=dict(request="0", requests=[said], fairness=[], vacant=[]))
        self.assertEqual(corpus.judged(want, result("verified-full", **claim))["pending"], [])
        for bad in (dict(refinements=[entry]),
                    claim | dict(fair=claim["fair"] | dict(requests=[said | dict(open=True)])),
                    claim | dict(fair=claim["fair"] | dict(requests=[said | dict(standing="constrained")])),
                    claim | dict(fair=claim["fair"] | dict(requests=[said | dict(index=1)]))):
            with self.assertRaises(AssertionError):
                corpus.judged(want, result("verified-full", **bad))


if __name__ == "__main__":
    unittest.main()
