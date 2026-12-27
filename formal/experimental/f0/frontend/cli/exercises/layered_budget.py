"""An oversized temporal product must not prevent a fair refinement."""

from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def layered_budget(exercise: Exercise) -> None:
    source = "layered_budget.spock"
    exercise.place(source, """
struct Spec { busy: Bool }
impl Spec {
    action start() -> Spec { Spec { busy: false } }
    action enter(self) -> Spec { require !self.busy; Spec { busy: true } }
    action finish(self) -> Spec { require self.busy; Spec { busy: false } }
    action next(self) -> Spec { any { self.enter(), self.finish() } }
}
spec goal {
    init = Spec::start;
    next = Spec::next;
    fairness = [weakly_fair(Spec::finish)];
}

struct State { phase: Int, tag: Int }
impl State {
    action start() -> State {
        any t in 0..180 { State { phase: 0, tag: t } }
    }
    action begin(self) -> State {
        require self.phase == 0;
        Self { ..self, phase: 1 }
    }
    action advance(self, i: Int) -> State {
        require self.tag % 2 == i && self.phase > 0;
        Self { ..self, phase: (self.phase + 1) % 3 }
    }
    action next(self) -> State { any { self.begin(), any i in 0..2 { self.advance(i) } } }
    fn image(self) -> Spec { Spec { busy: self.phase > 0 } }
    fn idle() -> Temporal { eventually(fn(s: State) { s.phase == 0 }) }
    fn responses() -> Temporal {
        all i in 0..11 {
            leads_to(fn(s: State) { s.tag % 11 == i && s.phase == 1 },
                     fn(s: State) { s.phase == 0 })
        }
    }
}
model both {
    init = State::start;
    next = State::next;
    properties = [State::responses, State::idle];
    fairness = [all i in 0..2 { weakly_fair(fn(s: State) { s.advance(i) }) }];
    refines = [goal via State::image];
}
""")
    request = exercise.sent(source, "both", cwd=exercise.home)
    engine = request["engine"]
    assert len(engine["certificate"]["nodes"]) == 540
    assert engine["fair"] == ["holds"] and engine["temporal"]["answers"] == ["holds", "holds"], engine

    # Eleven distinct responses need at least 2^11 - 1 arcs even on one state.
    # A fair-only retry cannot satisfy this control. The small sibling must also close.
    result = exercise.finite(request)
    assert result["status"] == "verified-projected", result
    assert result["receipt"]["statement"] == "BehaviorStatementV11.Claim", result
    assert [r["open"] for r in result["refinements"]] == [False], result
    assert [p["open"] for p in result["behavior"]["properties"]] == [True, False], result
    assert "properties" in dict(result["scope"]["omitted"]), result
