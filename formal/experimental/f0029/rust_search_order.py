"""#608. Exercise the installed CLI, including the capture-only profile."""
from __future__ import annotations

from hashlib import sha256
import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


SPOCK = Path(__file__).resolve().parents[3] / "spock"
FIXTURES = SPOCK / "crates/spock/tests/fixtures"

# Independent expectations for these unchanged inputs. Check Rust's own
# result as well as the two collectors' agreement with it.
COVERS = {"mc": 4, "bounded": 3, "one_proc": 3, "three_rms": 34, "tail": 13,
          "continuation_free": 2, "b0_safe": 2, "test": 1}
FAILURES = {"stationary": ("Counter::stationary", 2), "test": ("S::positive", 2),
            "two_procs": ("State::no_lost_update", 5), "zero": ("State::read_back", 2),
            "b0_bad": ("Lamps::daylight", 2)}


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def stable(report: dict) -> dict:
    return {key: value for key, value in report.items() if key != "seconds"}


def execute(cli: Path, source: Path, model: str, exit_code: int) -> tuple[dict, dict]:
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
    return stable(json.loads(ordinary.stdout)), event["program"]


def check(cli: Path, source: Path, model: str, exit_code: int, eligible: bool) -> dict:
    engine, program = execute(cli, source, model, exit_code)
    if exit_code == 0:
        require(engine["outcome"] == {"kind": "ok"} and engine["distinct"] == COVERS[model],
                f"{model}: wrong cover: {engine}")
    else:
        name, length = FAILURES[model]
        require(engine["outcome"] == {"kind": "invariant", "name": name}
                and len(engine["trace"]) == length, f"{model}: wrong violation: {engine}")
    digest = sha256(json.dumps(program, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    packets = set()
    invocations = set()
    for _ in range(2):
        proc = subprocess.run([cli, "check", "--experimental-certified-run",
                               "--experimental-require-certification", source, "--model", model],
                              capture_output=True, timeout=120)
        out = json.loads(proc.stdout)
        require(source.name in out["files"] and out.get("engine") and out["engine"]["exit"] == exit_code
                and stable(out["engine"]["report"]) == engine,
                f"{model}: engine observation changed: {out}")
        status = "eligible" if eligible else "unsupported"
        order = out.get("order", {})
        require(order.get("status") == status, f"{model}: expected {status}, got {out}")
        packet = order["packet_sha256"]
        invocation = out["invocation"]
        require(order["ir_sha256"] == digest and len(bytes.fromhex(packet)) == 32
                and packet not in packets and invocation and invocation not in invocations,
                f"{model}: wrong IR or stale packet")
        packets.add(packet)
        invocations.add(invocation)
        require(proc.returncode == out["exit"] == 15 and out["verdict"] == "incomplete"
                and out["evidence"] is None and "claim" not in out, f"{model}: {out}")
        if eligible:
            require("capture only" in out["error"], f"{model}: {out}")
        else:
            require(order["reason"] == "nested_action_continuation"
                    and "unsupported" in out["error"], f"{model}: {out}")
    print(f"{source.name} {model}: Rust {exit_code}, {status}, IR {digest}, fresh packets, "
          "strict 15, no evidence or claim")
    return program


def enabled_through_bind(cli: Path) -> None:
    # F0014 --certificate is separate from both experimental collectors.
    source = FIXTURES / "continuation_enabled/enabled_through_bind.spock"
    with TemporaryDirectory() as tmp:
        target = Path(tmp) / "refinement.json"
        result = subprocess.run([cli, "check", source.name, "--root", ".", "--model", "test",
                                 "--no-cache", "--no-config", "--certificate", target],
                                cwd=source.parent, capture_output=True, timeout=60)
        require(result.returncode == 22 and b"nested action continuation" in result.stderr
                and not target.exists(), f"legacy issued or wrong refusal: {result!r}")
        print(f"{source.name}: legacy 22, no certificate, {result.stderr.decode().strip()}")
    program = check(cli, source, "test", 0, False)
    # Generated refinement checks have binds of their own. Verify the actual
    # enabled target still has the bind that gave the discrepant result.
    actions = program["actions"]
    guard = actions[program["model"]["next"]]["body"]["If"]["cond"]
    wrapper, _ = guard["kind"]["Enabled"]
    callee = actions[wrapper]["body"]["Bind"]["action"]
    require(len(actions[callee]["body"]["Any"]) == 2, "missing two-way callee")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("install", type=Path)
    parser.add_argument("--b0", type=Path)
    parser.add_argument("--read-back", type=Path)
    parser.add_argument("--observations", type=Path)
    args = parser.parse_args()
    cli = args.install.resolve() / "spock"
    enabled_through_bind(cli)
    bound = FIXTURES / "continuation.spock"
    cases = [
        (bound, "bounded", 0, False),
        (bound, "stationary", 12, False),
        (FIXTURES / "continuation_identity.spock", "test", 12, False),
        (SPOCK / "specs/tcommit.spock", "three_rms", 0, False),
    ]
    if args.read_back:
        cases.extend((args.read_back.resolve(), name, code, False)
                     for name, code in [("tail", 0), ("zero", 12)])
    if not (cli.parent / "checker").exists():
        cases.append((FIXTURES / "continuation_free.spock", "continuation_free", 0, True))
    if args.b0:
        cases.extend((args.b0.resolve() / (name + ".spock"), name, code, True)
                     for name, code in [("b0_safe", 0), ("b0_bad", 12)])
    observations = []
    for case in cases:
        observations.append(dict(program=check(cli, *case), eligible=case[-1]))
    fault, program = execute(cli, FIXTURES / "continuation_fault.spock", "test", 150)
    require("division by zero" in fault["outcome"]["message"], f"wrong first fault: {fault}")
    print("continuation_fault.spock: Rust 150, division by zero")
    observations.append(dict(program=program, eligible=False))
    if args.observations:
        args.observations.write_text(json.dumps(observations))


if __name__ == "__main__":
    main()
