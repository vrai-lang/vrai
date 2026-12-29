from __future__ import annotations

import json
import os
from io import BytesIO

import pytest

from spock_trace.dst import SeedRun, WarmLoop


U64_MAX = (1 << 64) - 1


@pytest.mark.parametrize("field", ["seed", "steps"])
@pytest.mark.parametrize("value", [True, False, 1.5, 1.0, -1, U64_MAX + 1, None, "7"])
def test_invalid_warm_number(monkeypatch: pytest.MonkeyPatch, field: str, value: object) -> None:
    check_rejected_frame(monkeypatch, field, value)


@pytest.mark.parametrize("value", [None, False, 0, "{}", [], [["drop", 10]]])
def test_invalid_warm_faults(monkeypatch: pytest.MonkeyPatch, value: object) -> None:
    check_rejected_frame(monkeypatch, "faults", value)


def check_rejected_frame(monkeypatch: pytest.MonkeyPatch, field: str, value: object) -> None:
    monkeypatch.setenv("SPOCK_SEED", "77")
    monkeypatch.setenv("SPOCK_STEPS", "33")
    monkeypatch.setenv("SPOCK_FAULTS", "{}")
    first = b'{"seed":10,"steps":20,"faults":{"crash":15}}\n'
    second = {"seed": 11, "steps": 25, "faults": {"drop": 30}}
    second[field] = value
    reader = BytesIO(first + json.dumps(second).encode() + b"\n")
    writer = BytesIO()
    loop = WarmLoop.from_streams(reader, writer, fallback_to_env=True)
    seen: list[SeedRun] = []

    with pytest.raises(ValueError, match=field):
        loop.run(lambda seed, steps, faults: seen.append(SeedRun(seed, steps, faults)))

    assert seen == [SeedRun(10, 20, {"crash": 15})]
    assert writer.getvalue() == b'{"done":true}\n'
    assert loop.seeds_completed == 1
    assert loop.is_warm
    assert os.environ["SPOCK_SEED"] == "10"
    assert os.environ["SPOCK_STEPS"] == "20"
    assert json.loads(os.environ["SPOCK_FAULTS"]) == {"crash": 15}


def test_invalid_first_frame_does_not_fall_back_to_env() -> None:
    writer = BytesIO()
    loop = WarmLoop.from_streams(
        BytesIO(b'{"seed":true}\n'), writer, fallback_to_env=True, update_env=False
    )
    with pytest.raises(ValueError, match="seed"):
        loop.run(lambda *_: pytest.fail("dispatched an invalid seed or cold fallback"))
    assert writer.getvalue() == b""
    assert loop.seeds_completed == 0
    assert not loop.is_warm


def test_warm_u64_boundaries_and_omitted_fields() -> None:
    reader = BytesIO(
        b'{"seed":18446744073709551615,"steps":0,"faults":{"net":{"drop":0}}}\n'
        b'{"seed":0,"steps":18446744073709551615}\n'
        b'{}\n'
    )
    writer = BytesIO()
    loop = WarmLoop.from_streams(reader, writer, default_steps=42, update_env=False)
    assert list(loop) == [
        SeedRun(U64_MAX, 0, {"net": {"drop": 0}}),
        SeedRun(0, U64_MAX, {}),
        SeedRun(0, 42, {}),
    ]
    assert writer.getvalue() == b'{"done":true}\n' * 3
    assert loop.seeds_completed == 3
