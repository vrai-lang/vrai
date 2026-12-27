"""One unbracketed path names one predicate, including on inherited models."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def singleton_settings(exercise: Exercise) -> None:
    from exercise import CONSENT, CONSENT_REQUIRED, SLOT, STEP_SLOT

    source = exercise.home / "singletons.spock"
    source.write_text("""
struct State { n: Int }
fn enabled_start() -> Bool { true }
fn disabled_start() -> Bool { false }
impl State {
    action init() -> State { State { n: 0 } }
    action go(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn safe(self) -> Bool { self.n <= 1 }
    fn unit(self, after: State) -> Bool { after.n == 1 - self.n }
}
model base { init = State::init; next = State::go; }
model single { ..base; invariants = State::safe; }
model single_bad { ..single; next = State::jump; }
model assume { ..base; assumptions = enabled_start; invariants = [State::safe]; }
model assume_bad { ..assume; next = State::jump; }
model blocked { ..assume_bad; assumptions = disabled_start; }
model step { ..base; step_properties = State::unit; }
model step_bad { ..step; next = State::jump; }
model lemma { ..base; inductive = State::safe; }
model lemma_bad { ..lemma; next = State::jump; }
model expected { ..single; expect = invariant; }
model expected_bad { ..expected; next = State::jump; }
model expected_step { ..step; expect = step_property; }
model expected_step_bad { ..expected_step; next = State::jump; }
model named { ..single; expect = invariant(State::safe); }
model named_bad { ..named; next = State::jump; }
model named_step { ..step; expect = step_property(State::unit); }
model named_step_bad { ..named_step; next = State::jump; }
model wrong { ..single; expect = invariant(State::unit); }
""")

    for model in ("single", "assume", "step", "lemma"):
        step = model == "step"
        outcome = dict(kind="step_property", name="State::unit") if step else dict(kind="invariant", name="State::safe")
        for suffix, status, expected in [("", "verified-full", {"kind": "ok"}), ("_bad", "refuted", outcome)]:
            engine = exercise.report(str(source), model + suffix)
            assert engine["outcome"] == expected and not engine["unchecked"], engine
            result = exercise.run(str(source), model + suffix, status, room=())
            if suffix:
                assert result["failure"] == (STEP_SLOT if step else SLOT) and result["states"] == 2, result
            if step:
                assert result["step_properties"] == dict(position=2, names=["unit"]), result
            if model == "lemma":
                assert result["inductive"] == dict(position=2, names=["safe"]), result

    # A false assumption stops the load before the bad step can become a counterexample.
    blocked = exercise.report(str(source), "blocked")
    assert blocked["outcome"] == dict(kind="assumption", name="disabled_start"), blocked
    exercise.run(str(source), "blocked", "unverified", room=())

    # An expectation can change the ordinary exit code. It never supplies evidence.
    for model, failure in (("expected", SLOT), ("expected_step", STEP_SLOT),
                           ("named", SLOT), ("named_step", STEP_SLOT)):
        denied = exercise.run(str(source), model, "unverified", room=())
        assert denied["reason"].startswith(CONSENT_REQUIRED), denied
        ok = exercise.run(str(source), model, "verified-projected", CONSENT, room=())
        bad = exercise.run(str(source), model + "_bad", "refuted", CONSENT, room=())
        assert ok["scope"]["omitted"] == bad["scope"]["omitted"] == [["expect", 3]], (ok, bad)
        assert bad["failure"] == failure and bad["states"] == 2, bad

    # The linker resolves the argument. The validator must still check membership.
    wrong = exercise.finite(dict(graph=exercise.graph(str(source)), model="wrong", consent=True, limit=4200))
    assert wrong["status"] == "unverified" and "invalid or unsupported: expect" in wrong["reason"], wrong
