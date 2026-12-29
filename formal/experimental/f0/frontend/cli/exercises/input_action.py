"""A single input action remains a checked step even without a trace."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def input_action(exercise: Exercise) -> None:
    from exercise import ROOT, SLOT

    source = exercise.home / "input-action.spock"
    roles = ROOT / "formal/experimental/f0/frontend/cli/trace_roles.spock"
    source.write_text(roles.read_text() + """
impl State {
    fn unsent(self) -> Bool { !self.sent }
}
model driven { ..sender; inputs = State::send; }
model sent { ..driven; invariants = [State::unsent]; }
""")
    for model, status in [("driven", "verified-full"), ("sent", "refuted")]:
        ordinary = exercise.report(str(source), model)
        result = exercise.run(str(source), model, status, room=(), keep_receipt=True)
        if (result["status"] != status or result["receipt"]["trace"] != result["trace"]
                or result["trace"]["inputs"] != dict(position=2, names=["send"])):
            raise AssertionError(result)
        if model == "driven":
            if ordinary["outcome"] != dict(kind="ok"):
                raise AssertionError(ordinary)
        else:
            if ordinary["outcome"] != dict(kind="invariant", name="State::unsent"):
                raise AssertionError(ordinary)
            if [step["state"]["sent"] for step in ordinary["trace"]] != [False, True]:
                raise AssertionError(ordinary)
            if result["failure"] != SLOT or result["states"] != 2:
                raise AssertionError(result)
