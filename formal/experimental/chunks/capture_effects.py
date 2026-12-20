"""Collect raw #273 events from one unreduced Rust run of each effects model."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import secrets
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[3]
MODELS = ("two_counters", "init_order")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def capture(spock: Path, out: Path) -> None:
    if not out.is_absolute() or not spock.is_absolute():
        raise ValueError("expected absolute paths to spock and a fresh output directory")
    out.mkdir(mode=0o700)
    binary = digest(spock.read_bytes())
    for stem in MODELS:
        dest = out / stem
        entry = f"examples/effects/{stem}.spock"
        snapshot = dest / entry
        snapshot.parent.mkdir(parents=True)
        source = (ROOT / "spock" / entry).read_bytes()
        snapshot.write_bytes(source)
        # Same engine switches as #585 Frozen::new. No strict wrapper, no checker.
        env = {"VRAI_CAPTURE": secrets.token_hex(32), "SPOCK_VM": "1",
               "SPOCK_PACK": "0", "SPOCK_SROA": "0", "SPOCK_FLAT": "0"}
        args = ["check", entry, "--root", ".", "--model", "m", "--workers", "1",
                "--local", "--no-config", "--no-cache", "--no-gpu", "--ignore-expect", "--json"]
        result = subprocess.run([spock, *args], env=env, cwd=dest, capture_output=True, timeout=120)
        (dest / "stdout.json").write_bytes(result.stdout)
        (dest / "events.log").write_bytes(result.stderr)
        log = {"spock": binary, "source": digest(source), "args": args, "env": env,
               "exit": result.returncode, "stdout": digest(result.stdout), "events": digest(result.stderr)}
        (dest / "run.json").write_text(json.dumps(log, indent=2) + "\n")
        result.check_returncode()
        if snapshot.read_bytes() != source or digest(spock.read_bytes()) != binary:
            raise ValueError("capture inputs changed")
        print(stem, "run", env["VRAI_CAPTURE"], "events", log["events"])


if __name__ == "__main__":
    capture(Path(sys.argv[1]), Path(sys.argv[2]))
