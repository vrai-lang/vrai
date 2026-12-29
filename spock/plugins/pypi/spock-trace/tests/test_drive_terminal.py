"""Exercise drive's protocol and process exit together with a real child."""

import json
import signal
import sys
from pathlib import Path

import pytest

from spock_trace import DriveFailure, DriveReport, SpockProtocolError, drive

SUCCESS = {
    "seeds_run": 1,
    "steps": 0,
    "refused": 0,
    "unsupported": 0,
    "taken": {},
    "coverage": {
        "actions": [],
        "leaf_actions": [],
        "observed_fields": [],
        "spec_fields": [],
        "stutters": 0,
    },
}


class System:
    def observe(self) -> dict[str, int]:
        return {"n": 0}

    def apply(self, action: str, args: list[object]) -> None:
        pytest.fail("zero steps requested")


def run_peer(
    tmp_path: Path,
    report: object,
    status: int,
    *,
    early: bool = False,
    trailing: str = "",
    raw_terminal: str | None = None,
) -> DriveReport:
    peer = tmp_path / "spock"
    terminal = json.dumps({"done": report}) if raw_terminal is None else raw_terminal
    peer.write_text(f"""#!{sys.executable}
import json, os, signal, sys

signal.alarm(5)
if not {early}:
    print(json.dumps({{"protocol": 1, "inputs": []}}))
    print(json.dumps({{"start": {{"seed": 7}}}}), flush=True)
    if json.loads(sys.stdin.readline()) != {{"state": {{"n": 0}}}}:
        sys.exit(98)
terminal = {terminal!r}
if terminal:
    print(terminal, flush=True)
else:
    os.close(sys.stdout.fileno())
if sys.stdin.read():
    sys.exit(99)
if terminal:
    sys.stdout.write({trailing!r})
    sys.stdout.flush()
status = {status}
if status < 0:
    os.kill(os.getpid(), -status)
sys.exit(status)
""")
    peer.chmod(0o700)
    return drive("example.spock", System, seeds=range(7, 8), steps=0, spock_bin=peer)


def test_complete_success_requires_clean_exit(tmp_path: Path) -> None:
    assert run_peer(tmp_path, SUCCESS, 0) == DriveReport(seeds_run=1, coverage=SUCCESS["coverage"])


@pytest.mark.parametrize("status", [150, -signal.SIGTERM, 14, 16])
def test_success_followed_by_failed_exit(tmp_path: Path, status: int) -> None:
    with pytest.raises(SpockProtocolError) as error:
        run_peer(tmp_path, SUCCESS, status)
    assert error.value.exit_code == status


@pytest.mark.parametrize("field", SUCCESS)
def test_incomplete_success(tmp_path: Path, field: str) -> None:
    with pytest.raises(SpockProtocolError) as error:
        run_peer(tmp_path, {k: v for k, v in SUCCESS.items() if k != field}, 0)
    assert error.value.exit_code == 0


@pytest.mark.parametrize("report", [
    None,
    {**SUCCESS, "coverage": {}},
    {**SUCCESS, "steps": None},
    {**SUCCESS, "taken": {"put": False}},
    {**SUCCESS, "status": "failed"},
    {**SUCCESS, "failure": "coverage"},
    {"failure": "coverage"},
])
def test_invalid_or_conflicting_terminal(tmp_path: Path, report: object) -> None:
    with pytest.raises(SpockProtocolError) as error:
        run_peer(tmp_path, report, 0)
    assert error.value.exit_code == 0


@pytest.mark.parametrize("trailing", [
    json.dumps({"done": SUCCESS}) + "\n",
    '{"done":{"failure":"spec"}}\n',
    '{"start":{"seed":8}}\n',
    "truncated",
])
def test_done_must_be_last(tmp_path: Path, trailing: str) -> None:
    with pytest.raises(SpockProtocolError) as error:
        run_peer(tmp_path, SUCCESS, 0, trailing=trailing)
    assert error.value.exit_code == 0


def test_duplicate_done_in_one_message(tmp_path: Path) -> None:
    terminal = '{"done":{"failure":"spec"},"done":' + json.dumps(SUCCESS) + '}'
    with pytest.raises(SpockProtocolError, match="duplicate"):
        run_peer(tmp_path, None, 0, raw_terminal=terminal)


def test_eof_without_done_closes_input_before_waiting(tmp_path: Path) -> None:
    with pytest.raises(SpockProtocolError) as error:
        run_peer(tmp_path, None, 0, raw_terminal="")
    assert error.value.exit_code == 0


def test_drain_more_than_a_pipe_before_waiting(tmp_path: Path) -> None:
    with pytest.raises(SpockProtocolError) as error:
        run_peer(tmp_path, SUCCESS, 0, trailing="x" * (1 << 20))
    # A blocked writer would hit the child's alarm instead of exiting cleanly.
    assert error.value.exit_code == 0


def test_failure_exit_cannot_legitimize_a_mixed_report(tmp_path: Path) -> None:
    with pytest.raises(SpockProtocolError) as error:
        run_peer(tmp_path, {**SUCCESS, "failure": "coverage"}, 16)
    assert error.value.exit_code == 16


@pytest.mark.parametrize(("failure", "status"), [
    ("coverage", 16), ("refused_enabled", 14), ("conformance", 14), ("runtime", 150),
])
def test_drive_failure_keeps_details(tmp_path: Path, failure: str, status: int) -> None:
    report = {"failure": failure, "seed": 7, "step": 0, "inputs": [], "trace": "", "message": "why"}
    with pytest.raises(DriveFailure, match="why") as error:
        run_peer(tmp_path, report, status)
    assert (error.value.failure, error.value.seed, error.value.step) == (failure, 7, 0)


def test_spec_failure_before_hello(tmp_path: Path) -> None:
    with pytest.raises(DriveFailure, match="bad spec") as error:
        run_peer(tmp_path, {"failure": "spec", "message": "bad spec"}, 150, early=True)
    assert error.value.failure == "spec"
