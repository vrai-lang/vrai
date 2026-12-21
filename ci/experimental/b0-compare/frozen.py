"""The frozen B0 eligibility inventory, bound by digest to SHA256SUMS.

Everything downstream of the static rule (the route cross-check and its report)
takes its identities from here, never from a moving branch. A frozen file that
differs from its pin is a hard error.
"""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path

PINNED = ("eligible.json", "eligibility.json", "rule.md", "eligibility.py")
HERE = Path(__file__).resolve().parent


def load(here: Path = HERE) -> tuple[list[dict], str]:
    """Return the frozen identities and the sha256 of eligibility.json after checking every pin."""
    pins = dict(line.split()[::-1] for line in (here / "SHA256SUMS").read_text().splitlines())
    for name in PINNED:
        if name not in pins or sha256((here / name).read_bytes()).hexdigest() != pins[name]:
            raise SystemExit(f"{name} differs from SHA256SUMS")
    return json.loads((here / "eligibility.json").read_bytes())["identities"], pins["eligibility.json"]


def key(row: dict) -> tuple[str, str, str]:
    return row["snapshot"], row["entry"], row["model"]
