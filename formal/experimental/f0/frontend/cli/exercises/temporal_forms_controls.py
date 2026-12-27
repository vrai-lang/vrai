"""The same finishing transition through different temporal source forms."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def temporal_forms_controls(exercise: Exercise) -> None:
    from exercise import broken

    source = exercise.home / "temporal_forms.spock"
    source.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action leave(self) -> State { require self.n == 0; State { n: 1 } }
    action run(self) -> State { any { self.leave(), self } }
    fn done(self) -> Bool { self.n == 1 }
    fn reach() -> Temporal { eventually(State::done) }
    fn qualified() -> Temporal { State::reach() }
    fn closure() -> Temporal { eventually(fn(s: State) { s.n == 1 }) }
    fn explicit() -> Temporal { eventually(fn(s: State) -> Bool { s.n == 1 }) }
    fn weak() -> Temporal { weakly_fair(State::leave) }
    fn strong() -> Temporal { strongly_fair(State::leave) }
}
fn free_goal() -> Temporal { eventually(State::done) }
model base {
    init = State::init;
    next = State::run;
    fairness = [weakly_fair(State::leave)];
}
""")
    # Staying at zero forever is the only violation. Once leave fires it
    # disables itself permanently, so weak fairness also suffices for strong.
    targets = [(f"State::{name}", f"State::{name}") for name in
               ("qualified", "closure", "explicit", "weak", "strong")]
    targets.extend([("free_goal", "free_goal"), ("eventually(State::done)", "property 1")])
    with source.open("a") as out:
        for i, (target, _) in enumerate(targets):
            out.write(f"model fair_{i} {{ ..base; properties = [{target}]; }}\n")
            out.write(f"model idle_{i} {{ ..fair_{i}; fairness = []; }}\n")

    for i, (_, name) in enumerate(targets):
        for prefix in ("fair", "idle"):
            model = f"{prefix}_{i}"
            idle = prefix == "idle"
            stock = exercise.report(str(source), model)
            expected = {"kind": "property", "name": name} if idle else {"kind": "ok"}
            assert stock["outcome"] == expected and not stock["unchecked"], (model, stock)
            result = exercise.run(str(source), model, "refuted" if idle else "verified-full", room=())
            block = result.get("behavior") or result["temporal"]
            prop, = block["properties"]
            assert (prop["position"], prop["index"], prop["open"]) == (3, 0, False), result
            if idle:
                assert result["failure"] == broken(3), result
                assert block["lasso"]["states"] == [{"n": 0}], result
