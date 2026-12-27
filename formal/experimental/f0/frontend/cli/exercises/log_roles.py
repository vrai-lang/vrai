"""A decoder that can only send cannot exclude a hidden delivery from safety."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def log_roles(exercise: Exercise) -> None:
    from exercise import CONSENT, CONSENT_REQUIRED, ROOT, SLOT

    roles = ROOT / "formal/experimental/f0/frontend/cli/trace_roles.spock"
    source = exercise.home / "log-roles.spock"
    source.write_text(roles.read_text() + """
impl State {
    action decode(self, line: Int) -> State { self.send() }
}
model logged { ..network; log = State::decode; }
model delivered { ..logged; invariants = [State::pending]; }
model malformed { ..logged; log = State::send; }
""")
    scope = dict(omitted=[["inputs", 2], ["environment", 5], ["log", 6]], constraints=[], pending=[])
    for model, status in [("logged", "verified-projected"), ("delivered", "refuted")]:
        ordinary = exercise.report(str(source), model)
        denied = exercise.run(str(source), model, "unverified", room=())
        assert denied["reason"].startswith(CONSENT_REQUIRED), denied
        result = exercise.run(str(source), model, status, CONSENT, room=())
        assert result["scope"] == scope and result["hidden"] == dict(position=4, names=["deliver"]), result
        if model == "logged":
            assert ordinary["outcome"] == dict(kind="ok"), ordinary
        else:
            assert ordinary["outcome"] == dict(kind="invariant", name="State::pending"), ordinary
            assert result["states"] == len(ordinary["trace"]) == 3 and result["failure"] == SLOT, result

    refused = exercise.run(str(source), "malformed", "unverified", CONSENT, room=())
    assert "log names an action" in refused["reason"], refused
