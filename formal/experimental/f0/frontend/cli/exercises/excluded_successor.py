"""Kernel and installed controls for a state failure at the pruning boundary."""
from pathlib import Path
import shutil
import tempfile

import check
from exercise import Exercise


PILOT = "ci/language_coverage/pilot.spock"
STATUS = "refuted-at-excluded-successor"
BITS = """
struct State { n: u8, delta: i8 }
impl State {
    action init() -> State { State { n: 254, delta: 0 } }
    action next(self) -> State { State { n: 255, delta: -1 } }
    fn limit(self) -> Bool { self.n < 255 }
    fn inside(self) -> Bool { self.delta >= 0 }
}
model bits {
    init = State::init;
    next = State::next;
    constraints = [State::limit];
    invariants = [State::inside];
}
"""
SOURCE = """
struct State { n: 0..=3 }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State {
        State { n: if self.n == 3 { 1 / (self.n - 3) } else { self.n + 1 } }
    }
    fn limit(self, after: State) -> Bool { after.n <= 2 }
    fn small(self) -> Bool { self.n <= 1 }
    fn inside(self) -> Bool { self.n <= 2 }
    fn nonnegative(self) -> Bool { self.n >= 0 }
    fn faulty(self) -> Bool { 1 / (3 - self.n) >= 0 }
}
model edge {
    init = State::init;
    next = State::next;
    step_constraints = [State::limit];
    invariants = [State::nonnegative, State::inside];
}
model sooner { ..edge; constraints = [State::small]; }
model dirty { ..edge; invariants = [State::small, State::inside]; }
model earlier { ..edge; invariants = [State::inside, State::inside]; }
model fault { ..edge; invariants = [State::faulty, State::inside]; }
model broken_filter { ..edge; constraints = [State::faulty]; }
"""

# Change one condition at a time. Traces are last first in Lean.
CONTROLS = """import ExcludedReview
open F0.V11 ExcludedStatementV11 Lean
elab "excludedContext% " m:str : term => do
  return toExpr (← contextFile "graph.json" m.getString)
set_option maxRecDepth 65536
def atN (n : Int) : V := .con 0 [.int n]
def edge := excludedContext
def tr := [atN 3, atN 2, atN 1, atN 0]
example : accepts edge 1 tr = true := kernel_rfl%
example : accepts edge 1 [atN 3, atN 1, atN 0] = false := kernel_rfl%
example : accepts edge 1 [atN 3, atN 2, atN 1] = false := kernel_rfl%
example : accepts edge 1 [atN 3] = false := kernel_rfl%
example : accepts edge 1 [atN 2, atN 1, atN 0] = false := kernel_rfl%
example : accepts edge 0 tr = false := kernel_rfl%
example : accepts edge 2 tr = false := kernel_rfl%
-- Reaching the failure would mean continuing after a safe excluded state.
example : accepts (excludedContext% "sooner") 1 tr = false := kernel_rfl%
example : accepts (excludedContext% "dirty") 1 tr = false := kernel_rfl%
example : accepts (excludedContext% "earlier") 0 tr = true := kernel_rfl%
example : accepts (excludedContext% "earlier") 1 tr = false := kernel_rfl%
example : accepts (excludedContext% "fault") 0 tr = false := kernel_rfl%
example : accepts (excludedContext% "fault") 1 tr = false := kernel_rfl%
example : accepts (excludedContext% "broken_filter") 1 tr = false := kernel_rfl%
def narrower : F0.V11.Context := {edge with base := {edge.base with state := .tuple [.range 0 2]}}
example : accepts narrower 1 tr = false := kernel_rfl%
-- An evaluator gap is neither a pass nor a false predicate.
example : firstFailure [.gap .fuel, .verdict .fails] 1 = false := kernel_rfl%
example : firstFailure [.verdict .holds, .gap .fuel] 1 = false := kernel_rfl%
"""


def excluded_successor(exercise: Exercise) -> None:
    from test_corpus import corpus
    bits = exercise.home / "bits.spock"
    bits.write_text(BITS)
    edge = exercise.home / "edge.spock"
    edge.write_text(SOURCE)
    bit_trace = [dict(n=dict(type="u8", value="254"), delta=dict(type="i8", value="0")),
                 dict(n=dict(type="u8", value="255"), delta=dict(type="i8", value="-1"))]
    count_trace = [dict(n=n) for n in range(4)]
    for source, model, kind, invariant, expected in [
        (str(bits), "bits", "constraints", 0, bit_trace),
        (PILOT, "beyond", "constraints", 0, count_trace),
        (str(edge), "edge", "step_constraints", 1, count_trace),
    ]:
        stock = exercise.report(source, model)
        assert stock["outcome"]["kind"] == "invariant", stock
        trace = [step["state"] for step in stock["trace"]]
        assert trace == expected, trace
        result = exercise.run(source, model, STATUS, room=(), keep_receipt=True)
        corpus["shaped"](result)
        assert result["excluded_successor"] == dict(trace=trace, invariant=invariant, constraints=[[kind, 2]])
    # At 2 the earlier invariant fails on an admitted state. Keep the old result.
    admitted = exercise.run(str(edge), "dirty", "refuted", room=())
    assert admitted["states"] == 3 and "excluded_successor" not in admitted
    with tempfile.TemporaryDirectory() as tmp:
        job = Path(tmp)
        check.stage(job, exercise.sent(str(edge), "edge"))
        for name in ("ExcludedPropose.lean", "ExcludedReview.lean"):
            shutil.copyfile(check.HERE / name, job / name)
        (job / "ExcludedControls.lean").write_text(CONTROLS)
        for module in ("ExcludedPropose", "ExcludedReview", "ExcludedControls"):
            try:
                check.compile_module(exercise.lean, exercise.lib, job, module)
            except check.STOPPED:
                print((job / (module + ".log")).read_text()[:2000])
                raise
    for name, edit, why in [
        ("no receipt", "del result['receipt']", "no receipt"),
        ("other source", "result['receipt']['request'] = '0' * 64", "stale receipt"),
        ("ordinary refutation", "result['receipt']['statement'] = 'SourceStatementV11.Claim'", "swapped statement"),
        ("other index", "result['receipt']['excluded_successor']['invariant'] = 1", "swapped excluded successor"),
        ("wrong length", "result['states'] -= 1", "excluded successor scope drift"),
        ("jump", "for x in [result, result['receipt']]: x['excluded_successor']['trace'][2]['n'] = 1",
         "excluded successor drift"),
        ("other constraint", "for x in [result, result['receipt']]: x['excluded_successor']['constraints'][0][1] = 4"
         "\nresult['scope']['constraints'][0][1] = 4",
         "excluded successor drift"),
    ]:
        exercise.tampered(name, edit, why, PILOT, "beyond")
    exercise.run(PILOT, "boundary", "verified-full-constrained", room=())
