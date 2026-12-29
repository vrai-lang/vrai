"""Trace declarations partition the steps without changing the checked graph."""
from __future__ import annotations

from typing import TYPE_CHECKING

from exercise import CONSENT_REQUIRED, ROOT, SLOT

if TYPE_CHECKING:
    from exercise import Exercise


def imported_roles(exercise: Exercise) -> None:
    folder = exercise.home / "imported-roles"
    folder.mkdir()
    source = ROOT / "formal/experimental/f0/frontend/cli/trace_roles.spock"
    (folder / "lib.spock").write_text(source.read_text().split("model sender", 1)[0])
    (folder / "main.spock").write_text("""
use lib::State;
model m_hid { init = State::init; next = State::next; hidden = [State::deliver]; }
model m_in { init = State::init; next = State::next; inputs = [State::send]; }
""")
    for model, key, step, giver in [("m_hid", "hidden", "deliver", "environment"),
                                     ("m_in", "inputs", "send", "system")]:
        result = exercise.run("main.spock", model, "verified-full", cwd=folder, keep_receipt=True)
        trace = result["trace"]
        if (result["status"] != "verified-full" or trace["evidence"] != "declaration only"
                or result["receipt"]["trace"] != trace or trace[key] != dict(position=2, names=[step])
                or trace["owners"] != [["lib::State::send", "test"], ["lib::State::deliver", giver]]):
            raise AssertionError((model, result))


def trace_roles(exercise: Exercise) -> None:
    imported_roles(exercise)
    source = ROOT / "formal/experimental/f0/frontend/cli/trace_roles.spock"
    changed = exercise.home / "trace-ownership.spock"
    changed.write_text(source.read_text() + """
model no_inputs { ..network; inputs = []; }
model no_environment { ..network; environment = []; }
model implicit { init = State::init; next = State::next; hidden = State::deliver; }
model no_parent { ..implicit; environment = []; }
model repeated { ..network; inputs = [State::send, State::send]; }
model invisible { ..network; inputs = State::deliver; }
model logged_step { ..network; environment = State::send; }
model endpoint { ..network; inputs = State::next; }
impl State { action unrelated(self) -> State { self } }
model outside { ..network; inputs = State::unrelated; }
""")
    for model, send, deliver in [
        ("network", "test", "environment"), ("no_inputs", "system", "environment"),
        ("no_environment", "test", "system"), ("implicit", "test", "environment"),
        ("no_driver", "system", "system"), ("sender", "test", "system"),
        ("broken", "test", "environment"),
    ]:
        status = "refuted" if model == "broken" else "verified-full"
        result = exercise.run(str(changed), model, status, keep_receipt=True)
        trace = result["trace"]
        if (result["status"] != status or trace["evidence"] != "declaration only"
                or result["receipt"]["trace"] != trace
                or trace["owners"] != [["State::send", send], ["State::deliver", deliver]]):
            raise AssertionError((model, result))
        if model in ("network", "no_inputs", "no_environment", "broken"):
            if (trace["inputs"] != dict(position=2, names=[] if model == "no_inputs" else ["send"])
                    or trace["environment"] != dict(position=5, names=[] if model == "no_environment" else ["deliver"])
                    or trace["hidden"] != dict(position=4, names=["deliver"])):
                raise AssertionError((model, trace))
        if model == "broken" and (result["states"] != 3 or result["failure"] != SLOT or result["scope"]["omitted"]):
            raise AssertionError(result)

    graph = exercise.graph(str(changed))
    for model in ("no_parent", "repeated", "invisible", "logged_step", "endpoint", "outside"):
        refused = exercise.run(str(changed), model, "unverified")
        if not refused["reason"].startswith("engine refused: "):
            raise AssertionError((model, refused))
        behind = exercise.finite(dict(graph=graph, model=model, consent=False, limit=100))
        if behind["status"] != "unverified" or not behind["reason"].startswith(CONSENT_REQUIRED):
            raise AssertionError((model, behind))
