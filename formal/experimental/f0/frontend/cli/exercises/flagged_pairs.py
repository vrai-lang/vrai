"""Source-only pairs for extensions outside the matrix's default Rust profile."""
from __future__ import annotations

from exercise import CONSENT, COVERS, GUARDED, SLOT, Exercise


GENERIC = """
fn select_left<T>(x: T, y: T) -> T { x }
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action toggle(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn small(self) -> Bool { select_left(select_left(self.n, 2) < 2, false) }
}
model good { init = State::init; next = State::toggle; invariants = [State::small]; }
model bad { ..good; next = State::jump; }
"""

GHOST = """
struct State { n: Int, #seen: Int }
impl State {
    action init() -> State { State { n: 0, #seen: 0 } }
    action record(self) -> State { State { n: 1 - self.n, #seen: 1 - self.n } }
    action miss(self) -> State { State { ..self, n: 1 - self.n } }
    fn recorded(self) -> Bool { self.#seen == self.n }
}
model good { init = State::init; next = State::record; invariants = [State::recorded]; }
model bad { ..good; next = State::miss; }
"""

PREDICATE = """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action toggle(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn small() -> Temporal { always(fn(State { n }) { n <= 1 }) }
}
model good { init = State::init; next = State::toggle; properties = [State::small]; }
model bad { ..good; next = State::jump; }
"""


def flagged_pairs(exercise: Exercise) -> None:
    home = exercise.home
    for path, source in (("poly_pair.spock", GENERIC), ("ghost_pair.spock", GHOST)):
        exercise.place(path, source)
        exercise.run(path, "good", "verified-full", CONSENT, cwd=home, room=())
        bad = exercise.run(path, "bad", "refuted", CONSENT, cwd=home, room=())
        assert bad["failure"] == SLOT and bad["states"] == 2, bad

    # The standard build refuses both forms. The separate predicate
    # build supplies the engine's temporal evidence (v11/controls/predicates).
    path = "predicate_pair.spock"
    exercise.place(path, PREDICATE)
    for model in ("good", "bad"):
        refused = exercise.run(path, model, "unverified", CONSENT, cwd=home, room=())
        assert "unsupported predicate patterns" in refused["reason"], refused

    # A guard needs no temporal evidence. Also check both sides with the
    # finite reader alone, apart from the Rust refusal.
    guarded = GUARDED.replace("self.n <= 2", "self.n <= 1")
    for path, source, expected in (
        ("guard_pass.spock", guarded.replace("k < 2", "k < 1"), "verified-full"),
        ("guard_fail.spock", guarded, "refuted"),
    ):
        exercise.place(path, source)
        refused = exercise.run(path, "counter", "unverified", CONSENT, cwd=home, room=())
        assert "unsupported action match guards" in refused["reason"], refused
        raw = exercise.finite(dict(graph=exercise.graph(path, home), model="counter", consent=True, limit=10_000))
        assert raw["status"] == expected, raw
        if expected == "refuted":
            # The range check for n occupies slot zero.
            assert raw["failure"] == {"predicateFalse": {"slot": 1}} and raw["states"] == 3, raw

    # Neither a reachable nor an unreachable history goal is an invariant.
    # The standard checker must withhold a verdict for both carrier paths.
    keyed = COVERS.replace("any Reads", "Map<Bool, any Reads>").replace(
        "#reads: h", "#reads: { k -> h for k: Bool }")
    for carrier, source in (("field", COVERS), ("keyed", keyed)):
        for count in (0, 1):
            path = f"history_{carrier}_{count}.spock"
            exercise.place(path, source.replace("#count: 0", f"#count: {count}"))
            refused = exercise.run(path, "m", "unverified", CONSENT, cwd=home, room=())
            assert "covers goals" in refused["reason"], refused
            raw = exercise.finite(dict(graph=exercise.graph(path, home), model="m", consent=True, limit=10_000))
            assert raw["status"] == "unverified" and raw["reason"] == "unsupported source: unknown: covers", raw
