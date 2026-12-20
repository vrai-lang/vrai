"""#608. Exercise the installed CLI, including the capture-only profile."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys


FIXTURES = Path(__file__).resolve().parents[3] / "spock/crates/spock/tests/fixtures"


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def stable(report: dict) -> dict:
    return {key: value for key, value in report.items() if key != "seconds"}


def execute(cli: Path, source: Path, model: str, exit_code: int) -> tuple[dict, str]:
    # Match the collector's deterministic settings. Independently read the event
    # at the VM boundary, not an IR export from a different lowering.
    args = [cli, "check", source.name, "--root", ".", "--model", model, "--workers", "1",
            "--local", "--no-config", "--no-cache", "--no-gpu", "--ignore-expect", "--json"]
    env = dict(SPOCK_VM="1", SPOCK_PACK="0", SPOCK_SROA="0", SPOCK_FLAT="0")
    ordinary = subprocess.run(args, cwd=source.parent, env=env, capture_output=True, timeout=60)
    observed = subprocess.run(args, cwd=source.parent, env=dict(env, VRAI_CAPTURE="a" * 64),
                              capture_output=True, timeout=60)
    require(ordinary.returncode == observed.returncode == exit_code
            and stable(json.loads(ordinary.stdout)) == stable(json.loads(observed.stdout)),
            f"{model}: ordinary result {ordinary!r}")
    prefix = b"#273 execution "
    event, = [json.loads(line[len(prefix):]) for line in observed.stderr.splitlines()
              if line.startswith(prefix)]
    encoded = json.dumps(event["program"], sort_keys=True, separators=(",", ":")).encode()
    return stable(json.loads(ordinary.stdout)), sha256(encoded).hexdigest()


def check(cli: Path, source: Path, model: str, exit_code: int, eligible: bool) -> None:
    engine, digest = execute(cli, source, model, exit_code)
    prior = None
    for _ in range(2):
        proc = subprocess.run([cli, "check", "--experimental-certified-run",
                               "--experimental-require-certification", source, "--model", model],
                              capture_output=True, timeout=120)
        out = json.loads(proc.stdout)
        require(out.get("engine") and out["engine"]["exit"] == exit_code
                and stable(out["engine"]["report"]) == engine,
                f"{model}: engine observation changed: {out}")
        status = "eligible" if eligible else "unsupported"
        order = out.get("order", {})
        require(order.get("status") == status, f"{model}: expected {status}, got {out}")
        packet = order["packet_sha256"]
        require(order["ir_sha256"] == digest and len(bytes.fromhex(packet)) == 32
                and packet != prior, f"{model}: wrong IR or stale packet")
        prior = packet
        require(proc.returncode == out["exit"] == 15 and out["verdict"] == "incomplete"
                and out["evidence"] is None and "claim" not in out, f"{model}: {out}")
        if eligible:
            require("capture only" in out["error"], f"{model}: {out}")
        else:
            require(order["reason"] == "nested_action_continuation"
                    and "unsupported" in out["error"], f"{model}: {out}")
    print(f"{source.name} {model}: Rust {exit_code}, {status}, IR {digest}, fresh packets")


def main() -> None:
    cli = Path(sys.argv[1]).resolve() / "spock"
    check(cli, FIXTURES / "continuation.spock", "bounded", 0, False)
    check(cli, FIXTURES / "continuation.spock", "stationary", 12, False)
    check(cli, FIXTURES / "continuation_identity.spock", "test", 12, False)
    fault, _ = execute(cli, FIXTURES / "continuation_fault.spock", "test", 150)
    require("division by zero" in json.dumps(fault), f"wrong first fault: {fault}")
    print("continuation_fault.spock: Rust 150, division by zero")
    check(cli, FIXTURES / "continuation_free.spock", "continuation_free", 0, True)
    for arg in sys.argv[2:]:
        source = Path(arg).resolve()
        check(cli, source, source.stem, 12 if source.stem == "b0_bad" else 0, True)


if __name__ == "__main__":
    main()
