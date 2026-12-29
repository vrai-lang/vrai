"""An inline deadline and an imported free formula count the same changes."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def imported_deadline(exercise: Exercise) -> None:
    from exercise import CONSENT, broken, recalled

    folder = exercise.home / "deadlines"
    folder.mkdir()
    delivery = folder / "delivery.spock"
    delivery.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State {
        if self.n < 2 { any { self, State { n: self.n + 1 } } } else { self }
    }
    fn waiting(self) -> Bool { self.n == 0 }
    fn delivered(self) -> Bool { self.n == 2 }
}
fn timely() -> Temporal { within(2) { leads_to(State::waiting, State::delivered) } }
""")
    source = folder / "requested.spock"
    source.write_text("""
use delivery;
model allowed {
    init = delivery::State::init;
    next = delivery::State::next;
    properties = [delivery::timely];
}
model late {
    ..allowed;
    properties = [within(1) { leads_to(delivery::State::waiting, delivery::State::delivered) }];
}
""")
    allowed = exercise.report(str(source), "allowed")
    assert allowed["outcome"] == {"kind": "ok"} and not allowed["unchecked"], allowed
    ordinary = exercise.report(str(source), "late")
    assert ordinary["outcome"] == {"kind": "property", "name": "property 1"}, ordinary
    full = exercise.run(str(source), "allowed", "verified-full", room=())
    assert recalled(full) == [2], full
    failed = exercise.run(str(source), "late", "refuted", room=())
    assert failed["failure"] == broken(2) and recalled(failed) == [1], failed
    assert failed["past"]["lasso"]["states"] == [{"n": 0}, {"n": 1}, {"n": 2}], failed

    entry = source.read_bytes()
    original = delivery.read_bytes()
    assert original.count(b"within(2)") == 1

    def checked(status: str, bound: int) -> dict:
        # Match tampered's consent and limits so only the imported bound changes the request.
        result = exercise.run(str(source), "allowed", status, CONSENT, keep_receipt=True)
        receipt, past = result["receipt"], result["past"]
        assert receipt["statement"] == "PastStatementV11.Claim" and receipt["request"] == past["request"], result
        assert recalled(result) == [bound] and past["properties"][0]["position"] == 2, result
        if status == "verified-full":
            assert "scope" not in result, result
        else:
            assert result["failure"] == broken(2) and not result["scope"]["omitted"], result
            assert past["lasso"]["states"] == [{"n": 0}, {"n": 1}, {"n": 2}], result
        return result

    before = checked("verified-full", 2)
    try:
        delivery.write_bytes(original.replace(b"within(2)", b"within(1)"))
        assert source.read_bytes() == entry
        report = exercise.report(str(source), "allowed")
        assert report["outcome"] == {"kind": "property", "name": "delivery::timely"} and not report["unchecked"], report
        # Ordinary branching stops at the trigger. The checked path continues past the deadline.
        assert report["trace_kind"] == "branching_prefix", report
        assert report["trace"] == [dict(action=None, args=[], state=dict(n=0))], report
        after = checked("refuted", 1)
        assert after["receipt"]["request"] != before["receipt"]["request"], (before, after)
        exercise.tampered("allowed with the original deadline", f"result = {before!r}",
                          "stale receipt", str(source), "allowed")
    finally:
        delivery.write_bytes(original)
    assert source.read_bytes() == entry and delivery.read_bytes() == original
    restored = checked("verified-full", 2)
    assert restored["receipt"] == before["receipt"], (before, restored)
