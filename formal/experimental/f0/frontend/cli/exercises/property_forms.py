"""Each property asks its own question, including a request for weak fairness."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def property_forms(exercise: Exercise) -> None:
    from exercise import CONSENT, broken

    source = exercise.home / "property-forms.spock"
    source.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action other(self) -> State { self.next() }
    action excursion(self) -> State {
        any { self, State { n: 0 }, { require self.n == 0; any i in 1..4 { State { n: i } } } }
    }
    action ring(self) -> State { State { n: (self.n + 1) % 3 } }
    fn small(self) -> Bool { self.n <= 1 }
    fn zero(self) -> Bool { self.n == 0 }
    fn visits() -> Temporal { all i in 0..2 { eventually(fn(s: State) { s.n == i }) } }
    fn misses() -> Temporal { all i in 0..3 { eventually(fn(s: State) { s.n == i }) } }
    fn fair() -> Fairness { [weakly_fair(State::next)] }
    fn separate() -> Fairness { [weakly_fair(State::other)] }
    fn rotates() -> Fairness { [weakly_fair(State::ring)] }
    fn returns() -> Fairness { [weakly_fair(State::excursion)] }
}
fn stays_small() -> Temporal { always(State::small) }
model base {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
}
model mixed { ..base; properties = [stays_small, State::visits]; }
model mixed_bad { ..base; properties = [always(State::small), State::misses]; }
model earlier_bad { ..base; properties = [always(State::zero), State::visits]; }
model reversed_order { ..base; properties = [State::visits, always(State::small)]; }
model repeated { ..base; properties = [stays_small, stays_small]; }
model direct_bad { ..base; properties = [fn(s: State) { s.n == 1 }]; }
model combined { ..base; properties = [stays_small, State::visits, State::fair]; }
model remains_open { ..base; properties = [stays_small, State::visits, State::separate]; }
model one_named { ..base; properties = stays_small; }
model one_inline { ..base; properties = always(State::zero); }
model one_bound { ..base; properties = State::visits; }
model one_direct { ..base; properties = fn(s: State) { s.n == 0 }; }
model expected { ..base; properties = [always(State::zero)]; expect = property; }
model expected_named { ..one_named; expect = property(stays_small); }
model fair_toggler { ..base; properties = [State::fair]; }
model unfair_toggler { init = State::init; next = State::next; properties = [State::fair]; }
model choices {
    init = State::init;
    next = State::excursion;
    fairness = [weakly_fair(State::excursion)];
    properties = [State::returns];
}
model idle_choice { ..choices; fairness = []; }
model longer_cycle {
    init = State::init;
    next = State::ring;
    fairness = [weakly_fair(State::ring)];
    properties = [State::rotates];
}
""")

    def compare(model: str, status: str, *args: str, kind: str = "ok", name: str = "",
                unchecked: tuple[str, ...] = ()) -> dict:
        engine = exercise.report(str(source), model)
        expected = {"kind": kind}
        if name:
            expected["name"] = name
        assert engine["outcome"] == expected and engine["unchecked"] == list(unchecked), engine
        return exercise.run(str(source), model, status, *args, room=())

    for model in ("mixed", "reversed_order"):
        full = compare(model, "verified-full")
        assert [(p["index"], p["open"]) for p in full["behavior"]["properties"]] == [(0, False), (1, False)], full
    # A refutation must name the written position, independently of which reader selected it.
    later = compare("mixed_bad", "refuted", CONSENT, kind="property", name="State::misses")
    assert later["failure"] == broken(3, 1), later
    earlier = compare("earlier_bad", "refuted", CONSENT, kind="invariant", name="property 1",
                      unchecked=("State::visits",))
    assert earlier["failure"] == broken(3), earlier
    for model in ("one_named", "one_bound", "one_direct"):
        compare(model, "verified-full")
    repeated = compare("repeated", "verified-full")
    assert [p["index"] for p in repeated["temporal"]["properties"]] == [0, 1], repeated
    for model, kind in (("one_inline", "invariant"), ("direct_bad", "property")):
        failed = compare(model, "refuted", kind=kind, name="property 1")
        assert failed["failure"] == broken(3), failed
    expected = compare("expected", "refuted", CONSENT, kind="invariant", name="property 1")
    assert expected["failure"] == broken(3) and expected["scope"]["omitted"] == [["expect", 4]], expected
    named = compare("expected_named", "verified-projected", CONSENT)
    assert named["scope"]["omitted"] == [["expect", 4]], named

    # The toggle can change twice. It is always enabled and happens infinitely often on fair
    # behaviors. Requiring disabled states without checking the premise would falsely refute it.
    for model in ("fair_toggler", "choices"):
        result = compare(model, "verified-full")
        assert [p["open"] for p in result["behavior"]["properties"]] == [False], result
    for model, name, pos in (("unfair_toggler", "fair", 2), ("idle_choice", "returns", 3)):
        result = compare(model, "refuted", kind="property", name="State::" + name)
        assert result["failure"] == broken(pos) and result["behavior"]["lasso"]["states"], result

    # A third step is needed to get back. A different action in the same model
    # cannot borrow the next action's progress either.
    compare("longer_cycle", "unverified")
    combined = compare("combined", "verified-full")
    assert [p["open"] for p in combined["behavior"]["properties"]] == [False, False, False], combined
    partial = compare("remains_open", "verified-projected", CONSENT)
    assert [p["open"] for p in partial["behavior"]["properties"]] == [False, False, True], partial

    source = exercise.home / "requested-fairness.spock"
    source.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action finish(self, i: Int) -> State { require self.n == i; State { n: i + 1 } }
    action first(self) -> State { self.finish(0) }
    action next(self) -> State { any i in 0..2 { self.finish(i) } }
    action idle(self) -> State { self }
    fn done(self) -> Bool { self.n <= 2 }
    fn progress() -> Fairness {
        [all i in 0..2 { weakly_fair(fn(s: State) { s.finish(i) }) }]
    }
    fn bundle() -> Fairness { [weakly_fair(State::idle), weakly_fair(State::first)] }
}
model base {
    init = State::init;
    next = State::next;
    deadlock = false;
}
model enough { ..base; fairness = [weakly_fair(State::next)]; properties = [always(State::done), State::progress]; }
model insufficient { ..base; fairness = [weakly_fair(State::first)]; properties = [State::progress]; }
model stuck { ..base; properties = [weakly_fair(State::first)]; }
model stutter { ..base; properties = [weakly_fair(State::idle)]; }
model bundle { ..base; properties = [State::bundle]; }
model twice { ..base; properties = [weakly_fair(State::next)]; }
model strong { ..base; properties = [strongly_fair(State::first)]; }
""")
    # Only the model's fairness is assumed. The weaker assumption allows a loop at n = 1
    # where the second instance of the requested clause stays enabled forever.
    full = compare("enough", "verified-full")
    assert [p["open"] for p in full["behavior"]["properties"]] == [False, False], full
    failed = compare("insufficient", "refuted", kind="property", name="State::progress")
    assert failed["failure"] == broken(4) and failed["behavior"]["lasso"]["states"], failed
    for model, name in (("stuck", "property 1"), ("bundle", "State::bundle")):
        failed = compare(model, "refuted", kind="property", name=name)
        assert failed["failure"] == broken(3), failed
    # A stuttering action is disabled for fairness, even though its successor list is nonempty.
    compare("stutter", "verified-full")
    for model in ("twice", "strong"):
        compare(model, "unverified", kind="property", name="property 1")
