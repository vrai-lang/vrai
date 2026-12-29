from enum import Enum

import pytest

from spock_trace import Trace


class Field(Enum):
    N = "n"


@pytest.fixture(params=[(Field.N, "n"), ("n", Field.N)], ids=["enum-first", "str-first"])
def collision(request: pytest.FixtureRequest) -> dict[Field | str, int]:
    first, second = request.param
    return {first: 1, second: 2}


def test_rejects_duplicate_initial_key_before_append(collision: dict[Field | str, int]) -> None:
    trace = Trace()
    with pytest.raises(ValueError, match=r"init\.state.*duplicate.*'n'"):
        trace.init(collision)
    assert trace.lines() == ()


@pytest.mark.parametrize("field", ["state", "args"])
def test_rejects_nested_duplicate_before_append(
    collision: dict[Field | str, int], field: str
) -> None:
    trace = Trace({"n": 0})
    before = trace.to_ndjson()
    nested = {"items": [collision]}
    with pytest.raises(ValueError, match=rf"step\(add\)\.{field}.*duplicate.*'n'"):
        if field == "state":
            trace.step("add", state=nested)
        else:
            trace.step("add", args=[nested])
    assert trace.to_ndjson() == before


def test_accepts_enum_and_distinct_keys_per_object() -> None:
    trace = Trace({Field.N: 1})
    trace.step("add", {Field.N: 2, "m": 3}, args=[{"n": 1}])
    assert trace.lines() == (
        {"state": {"n": 1}},
        {"action": "add", "state": {"n": 2, "m": 3}, "args": [{"n": 1}]},
    )


def test_sanitize_keeps_last_value(collision: dict[Field | str, int]) -> None:
    trace = Trace(collision, sanitize=True)
    assert trace.lines() == ({"state": {"n": 2}},)
