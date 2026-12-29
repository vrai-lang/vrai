import pytest

from spock_trace import Trace

SCALAR = "\U0001f600"
PAIR = "\ud83d\ude00"


@pytest.fixture(params=[(SCALAR, PAIR), (PAIR, SCALAR)], ids=["scalar-first", "pair-first"])
def collision(request: pytest.FixtureRequest) -> dict[str, int]:
    first, second = request.param
    return {first: 1, second: 2}


def test_rejects_ambiguous_initial_keys_before_append(collision: dict[str, int]) -> None:
    trace = Trace()
    with pytest.raises(ValueError, match=r"init\.state.*duplicate JSON object key"):
        trace.init(collision)
    assert trace.to_ndjson() == ""


@pytest.mark.parametrize("field", ["state", "args"])
def test_rejects_nested_ambiguous_keys_before_append(
    collision: dict[str, int], field: str
) -> None:
    trace = Trace({"n": 0})
    before = trace.to_ndjson()
    nested = {"items": [collision]}
    with pytest.raises(ValueError, match=rf"step\(add\)\.{field}.*duplicate JSON object key"):
        if field == "state":
            trace.step("add", state=nested)
        else:
            trace.step("add", args=[nested])
    assert trace.to_ndjson() == before


def test_keeps_literal_backslashes_distinct_and_allows_reuse_across_objects() -> None:
    literal = r"\ud83d\ude00"
    trace = Trace({SCALAR: 1, literal: 2})
    trace.observe({PAIR: 3})
    assert trace.to_ndjson() == (
        '{"state":{"\\ud83d\\ude00":1,"\\\\ud83d\\\\ude00":2}}\n'
        '{"state":{"\\ud83d\\ude00":3}}\n'
    )
    assert trace.lines() == ({"state": {SCALAR: 1, literal: 2}}, {"state": {SCALAR: 3}})
