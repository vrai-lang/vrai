"""Installed experimental parent. Distinguish a clean deadlock from a guard fault."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HALT = Path(__file__).with_name("halt.spock")


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def run(binary: Path, directory: Path, fault: bool) -> None:
    source = directory / HALT.name
    body = HALT.read_bytes()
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
                f"wrong untyped deadlock refusal: {reply}")
    print(f"{report['outcome']['kind']}: ordinary {ordinary.returncode}, "
          f"strict {strict.returncode}, no receipt")


if __name__ == "__main__":
    for fault in (False, True):
        with TemporaryDirectory() as tmp:
            run(Path(sys.argv[1]).resolve(strict=True) / "spock", Path(tmp).resolve(), fault)
