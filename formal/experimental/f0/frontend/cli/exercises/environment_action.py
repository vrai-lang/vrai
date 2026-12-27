"""An environment step requires a hidden action, even with empty inputs."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def environment_action(exercise: Exercise) -> None:
    from exercise import CONSENT, CONSENT_REQUIRED, ROOT, SLOT

    source = exercise.home / "environment-action.spock"
    roles = ROOT / "formal/experimental/f0/frontend/cli/trace_roles.spock"
    source.write_text(roles.read_text() + """
model automatic { ..network; inputs = []; environment = State::deliver; }
model delivered { ..automatic; invariants = [State::pending]; }
model visible { ..automatic; hidden = []; }
""")
    scope = dict(omitted=[["inputs", 2], ["environment", 5]], constraints=[], pending=[])
    for model, status in [("automatic", "verified-projected"), ("delivered", "refuted")]:
        ordinary = exercise.report(str(source), model)
        denied = exercise.run(str(source), model, "unverified", room=())
        assert denied["reason"].startswith(CONSENT_REQUIRED), denied
        result = exercise.run(str(source), model, status, CONSENT, room=())
        assert result["scope"] == scope and result["hidden"] == dict(position=4, names=["deliver"]), result
        if model == "automatic":
            assert ordinary["outcome"] == dict(kind="ok"), ordinary
        else:
            assert ordinary["outcome"] == dict(kind="invariant", name="State::pending"), ordinary
            assert [step["state"]["delivered"] for step in ordinary["trace"]] == [False, False, True], ordinary
            assert result["failure"] == SLOT and result["states"] == 3, result

    refused = exercise.run(str(source), "visible", "unverified", CONSENT, room=())
    assert "isn't hidden" in refused["reason"], refused
