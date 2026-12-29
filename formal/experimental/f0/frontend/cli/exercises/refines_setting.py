"""Replacing next must blame the inherited refinement at its source occurrence."""
from __future__ import annotations

from hashlib import sha256
import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def refines_setting(exercise: Exercise) -> None:
    from exercise import CONSENT, failing
    from smoke import need_json

    source = exercise.home / "refines-setting.spock"
    path = str(source)
    template = """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action flip(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    action advance(self) -> State { any { self.flip(), self.jump() } }
    fn same(self) -> State { self }
    fn image(self) -> State { self }
}
spec toggle { init = State::init; next = State::flip; }
spec either { init = State::init; next = State::advance; }
model follows {
    init = State::init;
    next = State::flip;
    refines = [REQUESTS];
}
model skips { ..follows; next = State::jump; }
"""
    toggle = ("toggle", "same")
    either = ("either", "image")
    paired_jumps = []
    for order in [(toggle,), (toggle, either), (either, toggle)]:
        requests = ", ".join(f"{spec} via State::{mapping}" for spec, mapping in order)
        source.write_text(template.replace("REQUESTS", requests))
        for model, status in [("follows", "verified-full"), ("skips", "refuted")]:
            ordinary = exercise.report(path, model)
            assert ordinary["unchecked"] == [], ordinary
            # A counterexample decides only toggle. Consent is needed for the pending sibling.
            pending = model == "skips" and either in order
            flags = (CONSENT,) if pending else ()
            result = exercise.run(path, model, status, *flags, room=(), keep_receipt=True)
            print(json.dumps(dict(source=sha256(source.read_bytes()).hexdigest(), ordinary=ordinary, result=result)),
                  flush=True)

            # Exercise.request captures the CLI's bytes with consent enabled.
            raw = exercise.request(path, model)
            if not pending:
                raw = raw.replace(b'"consent":true', b'"consent":false')
            receipt = result["receipt"]
            assert receipt["statement"] == "RefineStatementV11.Claim", receipt
            assert receipt["request"] == sha256(raw).hexdigest(), receipt
            need_json(result["refinements"], [
                dict(position=2, index=i, spec=[spec], map=["State", mapping], standing="selected",
                     open=pending and spec == "either")
                for i, (spec, mapping) in enumerate(order)
            ])
            if model == "follows":
                assert ordinary["outcome"] == dict(kind="ok"), ordinary
                assert "failure" not in result and "scope" not in result, result
                continue

            assert ordinary["outcome"] == dict(kind="step_property", name="refines toggle via State::same"), ordinary
            need_json(ordinary["trace"], [dict(action=None, args=[], state=dict(n=0)),
                                          dict(action="State::jump", args=[], state=dict(n=2))])
            need_json(result["failure"], failing("Step", 2, order.index(toggle)))
            need_json(result["states"], 2)
            need_json(result["scope"], dict(omitted=[["refines", 2]] if pending else [], constraints=[],
                                            pending=[[2, ["either"], ["State", "image"]]] if pending else []))
            if pending:
                paired_jumps.append(receipt["request"])

    # Keep the same path, model and counterexample. Only the request order changed.
    before, after = paired_jumps
    assert before != after
    exercise.tampered("pre-reorder receipt", f"result['receipt']['request'] = {before!r}",
                      "stale receipt", path, "skips")
    for name, edit in [
        ("wrong occurrence", "result['failure']['refinementStep']['index'] = 0"),
        ("boolean occurrence", "result['failure']['refinementStep']['index'] = True"),
        ("swapped indices", "a, b = result['refinements']; a['index'], b['index'] = 1, 0"),
        ("swapped maps", "a, b = result['refinements']; a['map'], b['map'] = b['map'], a['map']"),
        ("missing sibling", "result['refinements'].pop(0)"),
    ]:
        exercise.tampered(name, edit, "refinement drift", path, "skips")
