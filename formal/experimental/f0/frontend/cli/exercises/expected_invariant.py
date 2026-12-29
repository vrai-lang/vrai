"""An inherited expectation names a predicate, while a refutation identifies its slot."""
from __future__ import annotations

from hashlib import sha256
import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from pathlib import Path

    from exercise import Exercise


def expected_invariant(exercise: Exercise) -> None:
    from exercise import CONSENT, CONSENT_REQUIRED
    from smoke import need_json

    text = """
struct State { n: Int }
struct Other { n: Int }
impl Other {
    fn small(s: Other) -> Bool { s.n < 2 }
}
impl State {
    action init() -> State { State { n: 0 } }
    action toggle(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn small(s: State) -> Bool { s.n < 2 }
    fn idle(s: State) -> Bool { s.n == 0 }
}
model toggle {
    init = State::init;
    next = State::toggle;
    invariants = State::small;
    expect = invariant(State::small);
}
model jump { ..toggle; next = State::jump; }
"""
    source = exercise.home / "expected-invariant.spock"
    source.write_text(text)
    path = str(source)
    scope = dict(omitted=[["expect", 3]], constraints=[], pending=[])
    trace = [dict(action=None, args=[], state=dict(n=0)),
             dict(action="State::jump", args=[], state=dict(n=2))]

    def assessed(row: dict, expected: str, matched: bool) -> bool:
        return (row["expected"] == f"invariant(State::{expected})" and row["unchecked"] == []
                and row["expectation_matched"] is matched and row["passed"] is matched)

    def fails_at(failure: dict, slot: int) -> bool:
        return failure == {"predicateFalse": {"slot": slot}} and type(failure["predicateFalse"]["slot"]) is int

    def compare(entry: Path, model: str, expected: str, slot: int | None) -> str:
        ordinary = exercise.report(str(entry), model)
        denied = exercise.run(str(entry), model, "unverified", room=())
        status = "refuted" if model == "jump" else "verified-projected"
        result = exercise.run(str(entry), model, status, CONSENT, room=(), keep_receipt=True)
        raw = exercise.request(str(entry), model)
        request = json.loads(raw)
        digest = sha256(raw).hexdigest()
        print(json.dumps(dict(source=sha256(entry.read_bytes()).hexdigest(), ordinary=ordinary, denied=denied,
                              engine=request["engine"], result=result)), flush=True)

        outcome = dict(kind="invariant", name="State::small") if model == "jump" else dict(kind="ok")
        assert ordinary["outcome"] == outcome and "back_to" not in ordinary, ordinary
        assert assessed(ordinary, expected, model == "jump" and expected == "small"), ordinary
        need_json(ordinary["trace"], trace if model == "jump" else [])
        assert denied["reason"].startswith(CONSENT_REQUIRED), denied
        need_json(denied["scope"], scope)
        need_json(result["scope"], scope)
        assert not {"test_grade", "grade", "matched", "expectation_matched", "passed"} & result.keys(), result
        assert request["model"] == model and request["consent"] is True, request
        need_json(result["receipt"], dict(statement="SourceStatementV11.Claim", request=digest))
        if slot is None:
            assert "failure" not in result, result
            return digest

        need_json(request["engine"]["trace"], [dict(state=step["state"]) for step in trace])
        need_json(result["states"], len(trace))
        assert fails_at(result["failure"], slot), result
        # Python considers false equal to 0 and true equal to 1.
        assert not fails_at({"predicateFalse": {"slot": bool(slot)}}, slot)
        if expected == "nonnegative":
            for passed in (False, True):
                invented = dict(ordinary, expectation_matched=True, passed=passed)
                assert not assessed(invented, expected, False), invented
            print(f"slot {slot}: rejected boolean slot and invented expectation match", flush=True)
        return digest

    compare(source, "toggle", "small", None)
    compare(source, "jump", "small", 0)

    # Keep the path, model and action fixed. Only small fails, in either order.
    sibling = source.with_name("expected-invariant-ordered.spock")
    small_last = "[State::nonnegative, State::small]"
    small_first = "[State::small, State::nonnegative]"
    exercise.mutate(sibling.name, path,
                    ("    fn idle", "    fn nonnegative(s: State) -> Bool { s.n >= 0 }\n    fn idle"),
                    ("invariants = State::small;", f"invariants = {small_last};"))
    match_last = compare(sibling, "jump", "small", 1)
    exercise.mutate(sibling.name, str(sibling), (small_last, small_first))
    match_first = compare(sibling, "jump", "small", 0)

    # Switching only the inherited expectation changes the grade and request for the same witness.
    exercise.mutate(sibling.name, str(sibling), ("invariant(State::small)", "invariant(State::nonnegative)"))
    miss_first = compare(sibling, "jump", "nonnegative", 0)
    exercise.tampered("previous expectation", f"result['receipt']['request'] = {match_first!r}",
                      "stale receipt", str(sibling), "jump")
    exercise.mutate(sibling.name, str(sibling), (small_first, small_last))
    miss_last = compare(sibling, "jump", "nonnegative", 1)
    assert len({match_last, match_first, miss_first, miss_last}) == 4

    # Check the reader independently of Rust's rejection of a malformed setting.
    for name, old, new in [
        ("unlisted", "invariant(State::small)", "invariant(State::idle)"),
        ("owner", "invariant(State::small)", "invariant(Other::small)"),
        ("type", "small(s: State)", "small(s: Other)"),
    ]:
        changed = exercise.mutate(f"expected-invariant-{name}.spock", path, (old, new))
        refused_cli = exercise.run(changed, "toggle", "unverified", CONSENT, cwd=exercise.home, room=())
        graph = exercise.graph(changed, exercise.home)
        refused = exercise.finite(dict(graph=graph, model="toggle", consent=True, limit=4200))
        print(json.dumps(dict(invalid=name, cli=refused_cli, reader=refused)), flush=True)
        assert refused["status"] == "unverified", (name, refused)
