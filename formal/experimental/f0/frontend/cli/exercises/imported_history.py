"""A history property can refer to predicates from another file."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def imported_history(exercise: Exercise) -> None:
    from exercise import CONSENT, broken, recalled

    folder = exercise.home / "history"
    folder.mkdir()
    stages = folder / "stages.spock"
    stages.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action advance(self) -> State { if self.n < 2 { State { n: self.n + 1 } } else { self } }
    action skip(self) -> State { State { n: 2 } }
    fn middle(self) -> Bool { self.n == 1 }
    fn done(self) -> Bool { self.n == 2 }
}
fn ordered() -> Temporal { always(State::done ==> once(State::middle)) }
""")
    source = folder / "entry.spock"
    source.write_text("""
use stages;
model ordered {
    init = stages::State::init;
    next = stages::State::advance;
    properties = [stages::ordered];
}
model shortcut { ..ordered; next = stages::State::skip; }
model inline {
    ..ordered;
    properties = [always(stages::State::done ==> since(stages::State::done, stages::State::middle))];
}
model shortcut_inline { ..inline; next = stages::State::skip; }
""")

    entry = source.read_bytes()
    original = stages.read_bytes()
    middle = b"fn middle(self) -> Bool { self.n == 1 }"
    assert original.count(middle) == 1
    changed = original.replace(middle, b"fn middle(self) -> Bool { self.n == 3 }")

    def checked(model: str, status: str) -> dict:
        # Match tampered's consent and limits so only the import changes the request.
        result = exercise.run(str(source), model, status, CONSENT, keep_receipt=True)
        receipt, past = result["receipt"], result["past"]
        assert receipt["statement"] == "PastStatementV11.Claim" and receipt["request"] == past["request"], result
        assert recalled(result) == ["past"] and past["properties"][0]["position"] == 2, result
        if status == "verified-full":
            assert "scope" not in result, result
        else:
            assert result["failure"] == broken(2) and not result["scope"]["omitted"], result
        return result

    for good, bad, name in (("ordered", "shortcut", "stages::ordered"),
                            ("inline", "shortcut_inline", "property 1")):
        ordinary = exercise.report(str(source), good)
        assert ordinary["outcome"] == {"kind": "ok"} and not ordinary["unchecked"], ordinary
        engine = exercise.report(str(source), bad)
        assert engine["outcome"] == {"kind": "property", "name": name}, engine
        full = exercise.run(str(source), good, "verified-full", room=())
        assert recalled(full) == ["past"], full
        failed = exercise.run(str(source), bad, "refuted", room=())
        assert recalled(failed) == ["past"] and failed["failure"] == broken(2), failed
        assert failed["past"]["lasso"]["states"] == [{"n": 0}, {"n": 2}], failed

        before = checked(good, "verified-full")
        try:
            stages.write_bytes(changed)
            assert source.read_bytes() == entry
            report = exercise.report(str(source), good)
            assert report["outcome"] == {"kind": "property", "name": name} and not report["unchecked"], report
            path = [{"n": 0}, {"n": 1}, {"n": 2}]
            assert [step["state"] for step in report["trace"]] == path, report
            after = checked(good, "refuted")
            assert after["past"]["lasso"]["states"] == path, after
            assert after["receipt"]["request"] != before["receipt"]["request"], (before, after)
            exercise.tampered(f"{good} with the original middle", f"result = {before!r}",
                              "stale receipt", str(source), good)
        finally:
            stages.write_bytes(original)
        assert source.read_bytes() == entry and stages.read_bytes() == original
        restored = checked(good, "verified-full")
        assert restored["receipt"] == before["receipt"], (before, restored)
