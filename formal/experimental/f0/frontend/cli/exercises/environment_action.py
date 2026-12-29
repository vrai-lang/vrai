"""An environment step requires a hidden action, even with empty inputs."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def environment_action(exercise: Exercise) -> None:
    from exercise import ROOT, SLOT

    source = exercise.home / "environment-action.spock"
    roles = ROOT / "formal/experimental/f0/frontend/cli/trace_roles.spock"
    source.write_text(roles.read_text() + """
model automatic { ..network; inputs = []; environment = State::deliver; }
model delivered { ..automatic; invariants = [State::pending]; }
model visible { ..automatic; hidden = []; }
""")
    for model, status in [("automatic", "verified-full"), ("delivered", "refuted")]:
        ordinary = exercise.report(str(source), model)
        result = exercise.run(str(source), model, status, room=(), keep_receipt=True)
        if (result["status"] != status or result["receipt"]["trace"] != result["trace"]
                or result["trace"]["environment"] != dict(position=5, names=["deliver"])):
            raise AssertionError(result)
        if model == "automatic":
            if ordinary["outcome"] != dict(kind="ok"):
                raise AssertionError(ordinary)
        else:
            if ordinary["outcome"] != dict(kind="invariant", name="State::pending"):
                raise AssertionError(ordinary)
            if [step["state"]["delivered"] for step in ordinary["trace"]] != [False, False, True]:
                raise AssertionError(ordinary)
            if result["failure"] != SLOT or result["states"] != 3:
                raise AssertionError(result)

    refused = exercise.run(str(source), "visible", "unverified", room=())
    if "isn't hidden" not in refused["reason"]:
        raise AssertionError(refused)
