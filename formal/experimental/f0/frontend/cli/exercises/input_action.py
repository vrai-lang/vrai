"""A single input action remains a checked step even without a trace."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def input_action(exercise: Exercise) -> None:
    from exercise import CONSENT, CONSENT_REQUIRED, ROOT, SLOT

    source = exercise.home / "input-action.spock"
    roles = ROOT / "formal/experimental/f0/frontend/cli/trace_roles.spock"
    source.write_text(roles.read_text() + """
impl State {
    fn unsent(self) -> Bool { !self.sent }
}
model driven { ..sender; inputs = State::send; }
model sent { ..driven; invariants = [State::unsent]; }
""")
    scope = dict(omitted=[["inputs", 2]], constraints=[], pending=[])
    for model, status in [("driven", "verified-projected"), ("sent", "refuted")]:
        ordinary = exercise.report(str(source), model)
        denied = exercise.run(str(source), model, "unverified", room=())
        assert denied["reason"].startswith(CONSENT_REQUIRED), denied
        result = exercise.run(str(source), model, status, CONSENT, room=())
        assert result["scope"] == scope, result
        if model == "driven":
            assert ordinary["outcome"] == dict(kind="ok"), ordinary
        else:
            assert ordinary["outcome"] == dict(kind="invariant", name="State::unsent"), ordinary
            assert [step["state"]["sent"] for step in ordinary["trace"]] == [False, True], ordinary
            assert result["failure"] == SLOT and result["states"] == 2, result
