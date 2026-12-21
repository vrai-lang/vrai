"""Replay of Lean's ordered outcomes against Rust's recorded rows (`just test`).

The Lean documents have the shape NestedEvents.lean writes. The flat controls' events are
the ones any-error/cases.py records for poszx and zx (`[0, OVER]` at MAX); the Rust rows
are observed.tsv's.
"""
import unittest
from pathlib import Path

from lean_compare import OVER, Difference, Result, compare, replay, rust_result

MAX = 2**63 - 1
OVERFLOW = {"kind": "undefined", "msg": OVER + ": 9223372036854775807 + 1"}
HERE = Path(__file__).resolve().parent
ROWS = {Path(line.split("\t")[0]).stem: line.split("\t")
        for line in (HERE / "observed.tsv").read_text().splitlines()[1:]}


def row(n, events, invariants=(), constraints=()):
    collected = next((e for e in events if isinstance(e, dict)), None)
    return {"n": n, "invariants": list(invariants), "constraints": list(constraints),
            "step": {"events": events,
                     "collected": collected or [e for e in events if isinstance(e, int)]}}


def doc(rows, init=(MAX,)):
    return {"init": {"events": list(init), "collected": list(init)}, "rows": rows,
            "truncated": False}


def flat(invariant_at_zero=None):
    """`any { S { n: 0 }, S { n: self.n + 1 } }` at MAX, with no bind."""
    inv = () if invariant_at_zero is None else (True,)
    zero = () if invariant_at_zero is None else (invariant_at_zero,)
    return doc([row(MAX, [0, OVERFLOW], inv), row(0, [0, 1], zero)])


class FlatControls(unittest.TestCase):
    def test_zx_agrees_on_the_events(self):
        self.assertEqual(compare(rust_result(ROWS["zx"]), replay(flat()))[0], "agree")

    def test_poszx_agrees_on_the_events(self):
        got = replay(flat(invariant_at_zero=False))
        self.assertEqual(got, Result("invariant", "-", [MAX, 0], 1))
        self.assertEqual(compare(rust_result(ROWS["poszx"]), got)[0], "agree")

    def test_the_walks_reading_drops_the_yield_before_the_fault(self):
        # What the harness read before: `collected`, no successors once there is an error.
        self.assertEqual(compare(rust_result(ROWS["zx"]), replay(flat(), "collected")),
                         ("DIAGNOSTIC", ["emitted"]))
        self.assertEqual(
            compare(rust_result(ROWS["poszx"]), replay(flat(invariant_at_zero=False), "collected"))[0],
            "OUTCOME")


class Replay(unittest.TestCase):
    def test_a_fault_with_no_yield_before_it_emits_nothing(self):
        # The shape `stepD .bind` gives a caller over a callee `[0, OVER]`: the collected
        # callee faults before the continuation runs (Eval.lean:470-474).
        got = replay(doc([row(MAX, [OVERFLOW])]))
        self.assertEqual(got, Result("error", OVER, [MAX], 0))
        self.assertEqual(compare(rust_result(ROWS["no_caller_fault"]), got),
                         ("DIAGNOSTIC", ["emitted"]))

    def test_an_excluded_successor_is_checked_but_not_explored(self):
        excluded = doc([row(MAX, [0, OVERFLOW], (True,), (True,)), row(0, [], (False,), (False,))])
        self.assertEqual(replay(excluded), Result("invariant", "-", [MAX, 0], 1))
        clean = doc([row(MAX, [0, OVERFLOW], (), (True,)), row(0, [], (), (False,))])
        self.assertEqual(replay(clean), Result("error", OVER, [MAX], 1))

    def test_a_violated_invariant_comes_before_a_constraint_fault(self):
        zero = {"kind": "undefined", "msg": "division by zero"}
        got = replay(doc([row(MAX, [0], (True,), (True,)), row(0, [], (False,), (zero,))]))
        self.assertEqual(got, Result("invariant", "-", [MAX, 0], 1))

    def test_successors_are_explored_breadth_first_with_their_trace(self):
        got = replay(doc([row(1, [2, 3], (True,)), row(2, [4], (True,)), row(3, [], (True,)),
                          row(4, [], (False,))], init=(1,)))
        self.assertEqual(got, Result("invariant", "-", [1, 2, 4], 3))

    def test_a_revisited_state_counts_but_is_not_explored_again(self):
        self.assertEqual(replay(doc([row(MAX, [MAX])])), Result("ok", "-", [], 1))

    def test_an_error_other_than_a_fault_keeps_its_kind(self):
        budget = {"kind": "limit", "msg": "a recursion deeper than 100000 calls"}
        self.assertEqual(replay(doc([row(MAX, [budget])])).identity,
                         "limit: a recursion deeper than 100000 calls")

    def test_a_state_past_the_bound_fails(self):
        with self.assertRaises(Difference):
            replay(doc([row(MAX, [5])]))


if __name__ == "__main__":
    unittest.main()
