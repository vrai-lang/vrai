"""#608. Challenge both legacy collectors with a checker that rubber-stamps its input."""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import json
import secrets
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FIXTURES = HERE.parents[2] / "spock/crates/spock/tests/fixtures"


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def digest(value: dict) -> str:
    return sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def run(install: Path, packets: Path) -> None:
    with TemporaryDirectory() as root:
        tools = Path(root).resolve()
        for name in ("spock", "ast_dump", "build.txt"):
            shutil.copy2(install / name, tools / name)
        checker = tools / "certified-check"
        marker = tools / "contact"
        checker.write_text('#!/bin/sh\ncat > "$0.packet"\necho accepted > "${0%/*}/contact"\necho certified\n')
        checker.chmod(0o700)
        # Capture both polarities for the independent Lean guard. No checker
        # runs in --emit-artifact mode.
        for model in ("one_proc", "two_procs"):
            source = HERE.parents[2] / "spock"
            p = subprocess.run([sys.executable, "-IB", source / "crates/spock/src/certified_run.py",
                                tools / "spock", "--emit-artifact", secrets.token_hex(32), "check",
                                "--experimental-certified-run", source / "specs/lost_update.spock",
                                "--model", model], capture_output=True, check=True, timeout=60)
            artifact = json.loads(p.stdout)["artifact"]
            (packets / f"{model}.json").write_text(artifact)
            # Challenge the standalone checker with a false annotation and
            # matching new packet digests. Only the IR exposes the bind.
            data = json.loads(artifact)
            receipt, expected = data.pop("receipt"), data.pop("expectedReceipt")
            require(receipt == expected == digest(data)
                    and data["order"] == dict(continuation=True, ir_sha256=digest(data["program"])),
                    f"{model}: legacy IR or packet digest disagrees")
            data["order"]["continuation"] = False
            forged = digest(data)
            (packets / f"{model}-forged.json").write_text(
                json.dumps(dict(data, receipt=forged, expectedReceipt=forged)))
        for strict in [False, True]:
            for fixture, model, code in [
                ("continuation_free", "continuation_free", 0),
                ("continuation", "bounded", 0),
                ("continuation", "stationary", 12),
                ("continuation_identity", "test", 12),
            ]:
                marker.unlink(missing_ok=True)
                args = [tools / "spock", "check", "--experimental-certified-run"]
                if strict:
                    args.append("--experimental-require-certification")
                p = subprocess.run([*args, FIXTURES / (fixture + ".spock"), "--model", model],
                                   capture_output=True, timeout=60)
                out = json.loads(p.stdout)
                label = f"{fixture} {model} strict={strict}"
                if fixture == "continuation_free":
                    status = out["verdict"] if strict else out["certification"]
                    require(marker.exists() and status == "certified" and p.returncode == 0,
                            f"{label}: control never reached the checker: {out}")
                    print(f"{label}: checker reached")
                    continue
                require(not marker.exists(), f"{label}: affected IR reached the checker")
                if strict:
                    require(p.returncode == 15 and out["verdict"] == "incomplete"
                            and out["engine"]["exit"] == code
                            and out["evidence"]["certification"]["status"] == "unsupported",
                            f"{label}: {out}")
                else:
                    require(p.returncode == code == out["exit"] and "evidence" not in out
                            and out["certification"].startswith("uncertified: unsupported"),
                            f"{label}: {out}")
                require("nested action continuation" in json.dumps(out), label)
                print(f"{label}: unsupported before dispatch, engine {code}")


if __name__ == "__main__":
    run(Path(sys.argv[1]), Path(sys.argv[2]))
