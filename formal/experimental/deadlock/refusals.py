"""Installed experimental parent. Distinguish a clean deadlock from a guard fault."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

# The host can invoke this file through f0029/../deadlock.
HERE = Path(__file__).resolve(strict=True).parent
HALT = HERE / "halt.spock"
HANDSHAKE = HERE.parents[2] / "spock/specs/two_phase_handshake.spock"


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def run(binary: Path, directory: Path, fault: bool) -> None:
    source = directory / HALT.name
    # Same transition system, unreviewed bytes. Only the exact source can issue.
    body = HALT.read_bytes() + (b"" if fault else b"\n")
    if fault:
        body = body.replace(b"self.x < 2", b"1 / (2 - self.x) >= 0")
    source.write_bytes(body)
    args = [binary, "check", source.name, "--root", ".", "--model", "halt"]
    ordinary = subprocess.run([*args, "--workers", "1", "--local", "--no-config", "--no-cache",
                               "--no-gpu", "--ignore-expect", "--json"], cwd=directory,
                              env={"SPOCK_VM": "1"}, capture_output=True, timeout=90)
    report = json.loads(ordinary.stdout)
    require(ordinary.returncode == (150 if fault else 11), "wrong ordinary exit")
    require(report["outcome"]["kind"] == ("error" if fault else "deadlock")
            and [s["state"] for s in report["trace"]] == [{"x": i} for i in range(3)],
            "wrong ordinary terminal state or cause")
    if fault:
        require("division by zero" in report["outcome"]["message"], "expected guard fault")
    strict = subprocess.run([*args, "--experimental-certified-run",
                             "--experimental-require-certification"], cwd=directory,
                            env={}, capture_output=True, timeout=90)
    reply = json.loads(strict.stdout)
    require(strict.returncode == reply["exit"] and reply["evidence"] is None
            and "claim" not in reply, f"unexpected evidence: {reply}")
    if fault:
        require(strict.returncode == 150 and reply["verdict"] == "evidence_failure"
                and reply["engine"] is None and "unsupported outcome" in reply["error"],
                f"fault confused with clean refusal: {reply}")
    else:
        require(strict.returncode == 15 and reply["verdict"] == "incomplete"
                and reply["engine"]["exit"] == 11
                and reply["engine"]["report"]["outcome"] == report["outcome"]
                and reply["engine"]["report"]["trace"] == report["trace"],
                f"wrong unreviewed deadlock refusal: {reply}")
    print(f"{report['outcome']['kind']}: ordinary {ordinary.returncode}, "
          f"strict {strict.returncode}, no receipt")


def unsupported(binary: Path) -> None:
    original = HANDSHAKE.read_bytes()
    cycle = HALT.read_bytes().replace(b"require self.x < 2;", b"").replace(
        b"self.x + 1", b"(self.x + 1) % 3")
    for label, model, body, states in (
        ("unrelated explicit policy", "halt", cycle, 3),
        ("different selection", "three_rms", original.replace(b"model mc", b"model three_rms"), 4),
        ("different transition", "mc", original.replace(b"p: (self.p + 1)", b"p: (self.p + 3)"), 4),
        ("byte-only change", "mc", original + b"\n", 4),
    ):
        require(body != original, "vacuous routing control")
        with TemporaryDirectory() as tmp:
            path = Path(tmp).resolve() / HANDSHAKE.name
            path.write_bytes(body)
            child = subprocess.run([binary, "check", "--experimental-certified-run",
                                    "--experimental-require-certification", path, "--model", model],
                                   env={}, capture_output=True, timeout=90)
            reply = json.loads(child.stdout)
            require(child.returncode == reply["exit"] == 15 and reply["verdict"] == "incomplete"
                    and reply["error"] == "no reviewed deadlock-enabled closure proof for this source and model"
                    and reply["evidence"] is None and "claim" not in reply
                    and reply["engine"]["exit"] == 0 and reply["engine"]["report"]["model"] == model
                    and reply["engine"]["report"]["outcome"]["kind"] == "ok"
                    and reply["engine"]["report"]["distinct"] == states,
                    f"{label}: expected unsupported {states}-state closure, got {reply}")
            print(f"{label}: engine 0, strict 15, no receipt")


if __name__ == "__main__":
    unsupported(Path(sys.argv[1]).resolve(strict=True) / "spock")
    for fault in (False, True):
        with TemporaryDirectory() as tmp:
            run(Path(sys.argv[1]).resolve(strict=True) / "spock", Path(tmp).resolve(), fault)
