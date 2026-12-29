"""Exercise the public readers with live trace goldens and exact subprocess replies."""

import json
import subprocess
from pathlib import Path
from typing import Any

import pytest

from spock_trace import (
    CoverageTracker,
    SpockConformanceError,
    SpockProtocolError,
    assert_conforms,
    check_trace,
    find_spock_binary,
)

GOLDEN = Path(__file__).resolve().parents[4] / "crates/spock/tests/golden/trace"
SPEC = GOLDEN / "golden.spock"
INPUT = (GOLDEN / "matches.jsonl").read_text()
PAIRS = {"matches": 0, "invariant": 12, "step_property": 13, "diverges": 14,
         "coverage": 16, "gate_failed": 16, "error": 150}


def golden(kind: str, version: int = 3) -> dict[str, Any]:
    name = "gate_failed" if kind == "coverage" else kind
    doc = json.loads((GOLDEN / f"{name}.json").read_text())
    doc["version"] = version
    doc["outcome"]["kind"] = kind
    if version < 3:
        del doc["unchecked"]
        doc["outcome"].pop("outside_bounds", None)
    if version == 1:
        del doc["mode"], doc["search"]
    return doc


@pytest.mark.parametrize("kind", [k for k in PAIRS if k != "coverage"] + ["gated_diverges"])
def test_live_trace(kind: str) -> None:
    expected = golden("diverges" if kind == "gated_diverges" else kind)
    tracker = CoverageTracker()
    report = check_trace(
        (GOLDEN / expected["trace"]).read_text(), SPEC, model="checked",
        spock_bin=find_spock_binary(), coverage=tracker,
        require_all_actions=kind in ("gate_failed", "gated_diverges"),
    )
    outcome = expected["outcome"]
    assert report.exit_code == PAIRS[outcome["kind"]]
    assert report.version == 3 and report.model == "checked"
    assert (report.matched, report.states) == (expected["matched"], expected["states"])
    if kind == "error":
        assert "State::nope" in report.outcome["message"] and "cause" not in report.outcome
    else:
        if kind == "gate_failed":
            outcome["kind"] = "coverage"
        assert report.outcome == outcome
    assert tracker.traces == int(kind == "matches")


@pytest.fixture
def peer(tmp_path: Path):
    binary = tmp_path / "spock"
    binary.write_text('#!/bin/sh\ncat >/dev/null\ncat "$0.json"\nexit "$(cat "$0.exit")"\n')
    binary.chmod(0o700)

    def reply(doc: object, status: int, model: str = "checked") -> dict[str, Any]:
        binary.with_suffix(".json").write_bytes(doc if isinstance(doc, bytes) else json.dumps(doc).encode())
        binary.with_suffix(".exit").write_text(str(status))
        return dict(spock_bin=binary, model=model, coverage=CoverageTracker())

    return reply


@pytest.mark.parametrize("name,model,kind,status", [
    ("mapping_error", "mapped", "mapping_error", 17), ("strict", "m", "inconclusive", 18),
])
def test_unsupported_live_outcome(peer, name, model, kind, status):
    data = (GOLDEN / f"{name}.jsonl").read_bytes()
    cmd = [find_spock_binary(), "trace", SPEC, "-", "--model", model, "--json"]
    if name == "strict":
        cmd.append("--strict")
    result = subprocess.run(cmd, input=data, capture_output=True, check=False)
    assert result.returncode == status and json.loads(result.stdout)["outcome"]["kind"] == kind
    with pytest.raises(SpockProtocolError, match=kind):
        check_trace(data.decode(), SPEC, **peer(result.stdout, status, model))


@pytest.fixture(params=[1, 2, 3])
def version(request) -> int:
    return request.param


@pytest.mark.parametrize("kind,status", PAIRS.items())
def test_supported_pair(peer, version, kind, status):
    doc = golden(kind, version)
    doc["extra"] = True
    if status == 16:
        doc["outcome"]["errors"] = ["first", "second"]
    if kind == "error":
        doc["model"] = None
    opts = peer(doc, status)
    report = check_trace(INPUT, SPEC, **opts)
    assert type(report.version) is int and report.version == version
    assert (report.model, report.exit_code) == (doc["model"], status)
    assert report.outcome == {**doc["outcome"], "kind": "coverage" if status == 16 else kind}
    assert opts["coverage"].traces == int(status == 0)
    if kind == "matches":
        assert (report.matched, report.most, report.generated) == (doc["matched"], doc["most"], doc["generated"])
    if status == 16:
        with pytest.raises(SpockConformanceError, match="first\n    - second"):
            assert_conforms(INPUT, SPEC, partial=True, **opts)
    if kind == "error":
        with pytest.raises(SpockProtocolError, match="State::nope"):
            assert_conforms(INPUT, SPEC, partial=True, **opts)


def reject(peer, doc, status=0, match=None):
    opts = peer(doc, status)
    with pytest.raises(SpockProtocolError, match=match):
        check_trace(INPUT, SPEC, **opts)
    assert opts["coverage"].traces == 0


@pytest.mark.parametrize("token", [
    "", "null", "true", "false", '"1"', '"2"', '"3"', "0", "-1", "4", "1.5", "2.9",
    "3.1", "4294967297", "[]", "{}", "1.0", "2.0", "3.0", "1e0",
])
def test_invalid_version(peer, token):
    doc = golden("matches")
    del doc["version"]
    raw = json.dumps(doc)
    if token:
        raw = '{"version":' + token + ',' + raw[1:]
    reject(peer, raw.encode(), match="version")


def test_invalid_envelope(peer, version):
    doc = golden("matches", version)
    raw = json.dumps(doc).encode()
    for data in (b"", b"?", raw[:-1], raw + b"{}", raw + b"]", b"[]", b"null"):
        reject(peer, data)
    del doc["outcome"]
    reject(peer, doc)
    for outcome in (None, 1, [], {}):
        reject(peer, dict(doc, outcome=outcome))
    for kind in (None, 1, [], ["matches"], "bogus", "skipped"):
        reject(peer, dict(doc, outcome={"kind": kind}))


@pytest.mark.parametrize("kind", ["coverage", "gate_failed", "error"])
def test_required_diagnostics(peer, version, kind):
    doc = golden(kind, version)
    field = "message" if kind == "error" else "errors"
    del doc["outcome"][field]
    reject(peer, doc, PAIRS[kind], field)
    for value in [None, 3] if kind == "error" else [None, [], "bad", ["bad", 3]]:
        reject(peer, dict(doc, outcome={"kind": kind, field: value}), PAIRS[kind], field)
    with pytest.raises(SpockProtocolError, match=field):
        assert_conforms(INPUT, SPEC, partial=True, **peer(doc, PAIRS[kind]))


def test_status_and_requested_model(peer, version):
    for kind, status in PAIRS.items():
        doc = golden(kind, version)
        for other in (0, 2, 12, 13, 14, 16, 17, 18, 20, 150, 99):
            if other != status:
                reject(peer, doc, other, "exit")
        if kind != "error":
            del doc["model"]
            reject(peer, doc, status, "model")
            reject(peer, dict(doc, model="other"), status, "model")
        else:
            del doc["outcome"]["kind"]
            reject(peer, doc, status, "kind")


@pytest.mark.parametrize("kind", ["matches", "error"])
def test_budget_marker(peer, version, kind):
    doc = golden(kind, version)
    doc["outcome"]["cause"] = "budget"
    reject(peer, doc, PAIRS[kind], "budget")
    if kind == "error":
        for status in (20, 2, 0):
            reject(peer, doc, status)
        for cause in (None, "other", 1):
            reject(peer, dict(doc, outcome=dict(doc["outcome"], cause=cause)), 20)
        for field in ("message", "kind"):
            reject(peer, dict(doc, outcome={k: v for k, v in doc["outcome"].items() if k != field}), 20)


def test_sampled_misses_and_malformed_coverage(peer, version):
    doc = golden("diverges", version)
    outcome = doc["outcome"]
    outcome["states"] = 4
    outcome["misses"][0]["why"].update(candidates=2, allowed=[1, 3])
    outcome["misses"] *= 3
    report = check_trace(INPUT, SPEC, **peer(doc, 14))
    assert report.states == 2 and report.outcome == outcome
    doc = golden("matches", version)
    del doc["coverage"]["spec_fields"]
    reject(peer, doc, match="spec_fields")


def test_unsigned_counts_before_credit(peer, version):
    doc = golden("matches", version)
    for count in (True, -1, 1.0, 2**64):
        reject(peer, dict(doc, states=count), match="states")
        reject(peer, dict(doc, coverage=dict(doc["coverage"], stutters=count)), match="stutters")


@pytest.mark.parametrize("field", ["matched", "most", "generated"])
@pytest.mark.parametrize("count", [True, False, -1, 1.0, 1.5, "1", [], {}, None, 2**64])
def test_invalid_optional_count_before_credit(peer, version, field, count):
    doc = golden("matches", version)
    doc[field] = count
    reject(peer, doc, match=field)


@pytest.mark.parametrize("count", [None, 0, 2**64 - 1], ids=["omitted", "zero", "maximum"])
def test_optional_count_defaults_and_limits(peer, version, count):
    doc = golden("matches", version)
    for field in ("matched", "most", "generated"):
        if count is None:
            del doc[field]
        else:
            doc[field] = count
    opts = peer(doc, 0)
    report = check_trace(INPUT, SPEC, **opts)
    expected = 0 if count is None else count
    assert (report.matched, report.most, report.generated) == (expected, expected, expected)
    assert report.matches and opts["coverage"].traces == 1
