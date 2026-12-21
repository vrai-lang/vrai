"""Replay of Lean's ordered outcomes against Rust's recorded rows (`just test`).

The Lean documents have the shape NestedEvents.lean writes. The flat controls' events are
the ones any-error/cases.py records for poszx and zx (`[0, OVER]` at MAX); the Rust rows
are observed.tsv's.
"""
import io
import json
import stat
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import lean_compare
from lean_compare import (CERT, CONTROLS, OVER, PREDICT, Difference, Result, certification,
                          check, compare, replay, rust_result)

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


def control_docs() -> dict:
    return {"zx": flat(), "poszx": flat(invariant_at_zero=False)}


def run_check(docs: list[tuple[str, dict]], observed: Path | None = None) -> int:
    """`check` on a lean.jsonl of these documents, in this order; output discarded."""
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        lines = [json.dumps({"name": n, "lean": d}) for n, d in docs]
        (work / "lean.jsonl").write_text("\n".join(lines) + "\n")
        args = {} if observed is None else {"observed": observed}
        with redirect_stdout(io.StringIO()):
            return check(work, **args)


def inventory(controls: dict | None = None) -> list[tuple[str, dict]]:
    # The fixtures' documents only need to replay; the controls are the subject here.
    fixtures = [(n, doc([row(MAX, [OVERFLOW])])) for n in PREDICT]
    return fixtures + list((controls or control_docs()).items())


class Controls(unittest.TestCase):
    def test_the_recorded_control_sequences_pass(self):
        self.assertEqual(run_check(inventory()), 1)  # the fixtures disagree, the controls pass

    def test_zx_must_yield_zero_first(self):
        bad = control_docs()
        bad["zx"] = doc([row(MAX, [1, OVERFLOW]), row(1, [1, 2])])
        with self.assertRaises(Difference):
            run_check(inventory(bad))

    def test_poszx_must_fault_with_overflow(self):
        bad = control_docs()
        zero = {"kind": "undefined", "msg": "division by zero"}
        bad["poszx"] = doc([row(MAX, [0, zero], (True,)), row(0, [0, 1], (False,))])
        with self.assertRaises(Difference):
            run_check(inventory(bad))

    def test_zx_must_collect_the_overflow(self):
        bad = control_docs()
        bad["zx"]["rows"][0]["step"]["collected"] = {"kind": "unsupported", "msg": "an action"}
        with self.assertRaises(Difference):
            run_check(inventory(bad))

    def test_the_controls_must_start_at_max(self):
        bad = control_docs()
        bad["zx"]["init"] = {"events": [0], "collected": [0]}
        with self.assertRaises(Difference):
            run_check(inventory(bad))


    def assert_init_refused(self, name: str, field: str, value) -> None:
        bad = control_docs()
        bad[name]["init"][field] = value
        # Refused for the init it was given, not for a consequence further on.
        with self.assertRaisesRegex(Difference, f"control {name}: init "):
            run_check(inventory(bad))

    def test_poszx_init_must_collect_max(self):
        self.assert_init_refused("poszx", "collected", {"kind": "unsupported", "msg": "invalid init"})

    def test_zx_init_must_collect_max_alone(self):
        self.assert_init_refused("zx", "collected", [MAX, 0])

    def test_init_values_must_be_integers(self):
        for field in ("events", "collected"):
            for value in ([True], [float(MAX)], [str(MAX)]):
                with self.subTest(field=field, value=value):
                    self.assert_init_refused("zx", field, value)

class Duplicates(unittest.TestCase):
    def test_a_duplicate_fixture_document_is_refused(self):
        failing = doc([row(MAX, [OVERFLOW])])
        docs = inventory()
        docs.insert(0, ("poszx", failing))
        with self.assertRaises(Difference):
            run_check(docs)

    def test_a_duplicate_state_row_is_refused(self):
        with self.assertRaises(Difference):
            # The second row would make it ok; the first is the fault.
            replay(doc([row(MAX, [OVERFLOW]), row(MAX, [MAX])]))

    def test_a_duplicate_observed_row_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            lines = (lean_compare.HERE / "observed.tsv").read_text().splitlines()
            observed = Path(tmp) / "observed.tsv"
            observed.write_text("\n".join([lines[0], lines[1], *lines[1:]]) + "\n")
            with self.assertRaises(Difference):
                run_check(inventory(), observed)


FAKE_SPOCK = """#!/usr/bin/env python3
import sys
from pathlib import Path
args = sys.argv[1:]
name = Path(args[-1]).stem
exits = {"enabled_guard_only": 0, "caller_fault_first": 150, "invariant_vs_callee_fault": 12}
if name == "enabled_guard_only":
    Path(args[args.index("--certificate") + 1]).write_text("{}")
sys.exit(exits[name])
"""


class Certification(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.work = Path(self.tmp.name)
        (self.work / "formal" / "Cert").mkdir(parents=True)  # where spockworld runs
        self.spock = self.work / "spock"
        self.spock.write_text(FAKE_SPOCK)
        self.spock.chmod(self.spock.stat().st_mode | stat.S_IXUSR)

    def tearDown(self):
        self.tmp.cleanup()

    def cert(self, binary: Path, world: list[str]) -> int:
        with redirect_stdout(io.StringIO()):
            return certification(binary, self.work, self.work, world=world)

    def test_the_expected_issuance_passes(self):
        self.assertEqual(self.cert(self.spock, ["/usr/bin/true"]), 0)

    def test_a_binary_that_always_fails_does_not_pass(self):
        self.assertEqual(self.cert(Path("/usr/bin/false"), ["/usr/bin/true"]), 1)

    def test_a_binary_that_always_succeeds_does_not_pass(self):
        self.assertEqual(self.cert(Path("/usr/bin/true"), ["/usr/bin/true"]), 1)

    def test_a_refused_certificate_fails(self):
        self.assertEqual(self.cert(self.spock, ["/usr/bin/false"]), 1)

    def test_a_missing_spockworld_fails(self):
        self.assertEqual(self.cert(self.spock, [str(self.work / "no-spockworld")]), 1)

    def test_every_probe_fixture_has_an_expectation(self):
        self.assertEqual(sorted(CERT), sorted(lean_compare.CERT_EXPECT))


if __name__ == "__main__":
    unittest.main()
