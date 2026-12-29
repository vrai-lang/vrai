"""Only strong fairness forces a repeatedly enabled exit."""
from __future__ import annotations

from hashlib import sha256
import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def strong_setting(exercise: Exercise) -> None:
    from exercise import broken, judged
    from smoke import need_json

    source = exercise.home / "strong-setting.spock"
    template = """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action turn(self) -> State { require self.n < 2; State { n: 1 - self.n } }
    action finish(self) -> State { require self.n == 1; State { n: 2 } }
    action run(self) -> State { any { self.turn(), self.finish() } }
    fn done(self) -> Bool { self.n == 2 }
    fn finishes() -> Temporal { eventually(State::done) }
}
model required {
    init = State::init;
    next = State::run;
    fairness = [weakly_fair(State::run), strongly_fair(State::finish)];
    properties = [State::finishes];
    deadlock = false;
}
model missed {
    ..required;
    fairness = [weakly_fair(State::run), weakly_fair(State::finish)];
}
model finish_first {
    ..required;
    fairness = [STRENGTH(State::finish), weakly_fair(State::run)];
}
"""
    path = str(source)

    def compare(model: str, strong: bool) -> str:
        ordinary = exercise.report(path, model)
        result = exercise.run(path, model, "verified-full" if strong else "refuted", room=(), keep_receipt=True)
        print(json.dumps(dict(source=sha256(source.read_bytes()).hexdigest(), ordinary=ordinary, result=result)),
              flush=True)
        assert ordinary["unchecked"] == [], ordinary
        # Both request capture and tampering use consent. The checks above run without it.
        raw = exercise.request(path, model)
        digest = sha256(raw.replace(b'"consent":true', b'"consent":false')).hexdigest()
        need_json(result["receipt"], dict(statement="TemporalStatementV11.Claim", request=digest))
        temporal = result["temporal"]
        assert temporal["request"] == digest, temporal
        need_json(temporal["properties"], judged(True))
        if strong:
            assert ordinary["outcome"] == dict(kind="ok"), ordinary
            assert "lasso" not in temporal and "failure" not in result and "scope" not in result, result
        else:
            assert ordinary["outcome"] == dict(kind="property", name="State::finishes"), ordinary
            # Both edges must be turns, including the return from 1 to 0. Neither visits done.
            loop = dict(back=0, states=[dict(n=0), dict(n=1)])
            need_json(dict(back=ordinary["back_to"], states=[step["state"] for step in ordinary["trace"]]), loop)
            need_json(result["failure"], broken(3))
            need_json(result["scope"], dict(omitted=[], constraints=[], pending=[]))
            need_json(result["states"], 2)
            need_json(temporal["lasso"], loop)
        return sha256(raw).hexdigest()

    source.write_text(template.replace("STRENGTH", "strongly_fair"))
    compare("required", True)
    compare("missed", False)
    strong_request = compare("finish_first", True)

    # Same source path, model, order and options. Only the strength of finish changes.
    source.write_text(template.replace("STRENGTH", "weakly_fair"))
    weak_request = compare("finish_first", False)
    assert strong_request != weak_request
    for name, edit, reason in [
        ("strong receipt for weak finish", f"result['receipt']['request'] = {strong_request!r}", "stale receipt"),
        ("false return to 1", "result['temporal']['lasso']['back'] = 1", "lasso drift"),
        ("missing goal", "result['temporal']['properties'].clear()", "property drift"),
        ("boolean index", "result['failure']['propertyFalse']['index'] = False", "property drift"),
        ("boolean state", "result['temporal']['lasso']['states'][1]['n'] = True", "lasso drift"),
        ("numeric open", "result['temporal']['properties'][0]['open'] = 0", "invalid type: integer `0`, expected a boolean"),
    ]:
        exercise.tampered(name, edit, reason, path, "finish_first")
