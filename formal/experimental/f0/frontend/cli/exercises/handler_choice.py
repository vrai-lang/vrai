from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def handler_choice(exercise: Exercise) -> None:
    """The same send actions preserve State::whole with a bag but can lose a message with a slot."""
    from exercise import CONSENT, ROOT

    source = "formal/experimental/f0/frontend/v11/controls/handle/post.spock"
    clock = dict(position=1, effect="Clock", handler="Wrap")
    bag = dict(position=3, effect="Net", handler="Bag")
    slot = dict(position=0, effect="Net", handler="Slot")

    def check(path: str, model: str, holds: bool, *args: str) -> dict:
        ordinary = exercise.report(path, model)
        print(json.dumps(ordinary), flush=True)
        outcome = dict(kind="ok") if holds else dict(kind="invariant", name="State::whole")
        assert ordinary["outcome"] == outcome and not ordinary["unchecked"], ordinary
        if not holds:
            assert [step["state"]["lost"] for step in ordinary["trace"]] == [0, 0, 1], ordinary
        result = exercise.run(path, model, "verified-full" if holds else "refuted", *args,
                              room=(), keep_receipt=True)
        print(json.dumps(result), flush=True)
        assert result["receipt"]["statement"] == "ComposeStatementV11.Claim", result
        if not holds:
            # The range check and State::few precede State::whole.
            assert result["failure"] == dict(predicateFalse=dict(slot=2)) and result["states"] == 3, result
        return result

    safe = check(source, "bag", True)
    assert safe["handlers"] == [clock, bag], safe
    failed = check(source, "slot_loses", False)
    assert failed["handlers"] == [slot, clock], failed

    # Keep both requests at one temporary path. Match the consent flag used by tampered.
    copy = exercise.home / source
    copy.parent.mkdir(parents=True, exist_ok=True)
    original = (ROOT / source).read_bytes()
    copy.write_bytes(original)
    before = check(str(copy), "bag", True, CONSENT)
    assert before["handlers"] == [clock, bag], before

    # The stops model also binds Net to Bag. Change only the binding inside bag.
    prefix, start, rest = original.partition(b"model bag {")
    body, end, suffix = rest.partition(b"}")
    binding = b"type Net = Bag;"
    assert start and end and body.count(binding) == 1
    copy.write_bytes(prefix + start + body.replace(binding, b"type Net = Slot;") + end + suffix)
    after = check(str(copy), "bag", False, CONSENT)

    def bound_in_place(handlers: list[dict]) -> bool:
        return handlers == [clock, dict(position=3, effect="Net", handler="Slot")]

    assert bound_in_place(after["handlers"]), after
    wrap, net = after["handlers"]
    assert not bound_in_place([wrap, dict(net, position=slot["position"])])
    assert not bound_in_place([dict(wrap, position=net["position"]), dict(net, position=wrap["position"])])
    print("rejected Slot at 0 and swapped Clock/Net positions", flush=True)
    assert after["receipt"]["request"] != before["receipt"]["request"], (before, after)
    exercise.tampered("Bag receipt for Slot", f"result['receipt'] = {before['receipt']!r}",
                      "stale receipt", str(copy), "bag")
