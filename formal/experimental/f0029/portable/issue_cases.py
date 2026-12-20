"""Producer contract checks against an accepted M8 capture. No proof credit."""

from copy import deepcopy
import json
from pathlib import Path
import sys

from issue import canonical, digest, project


def cases(saved: Path) -> None:
    row = json.loads((saved / "report.json").read_bytes())
    packet = (saved / "packet.json").read_bytes()
    original = project(canonical(row), packet)
    if original != (Path(__file__).parent / "examples/publish.json").read_bytes():
        raise ValueError("accepted capture no longer reproduces the portable publish example")
    artifact = json.loads(original)
    if digest(canonical(artifact["claim"])) != artifact["seal"]:
        raise ValueError("bad portable seal")
    if digest(canonical(artifact["surface"])) != artifact["claim"]["export"]:
        raise ValueError("bad export")
    # #582 keeps the decisive fields identical in both outer schema versions.
    for version in (2, 3):
        row["evidence"]["schema"] = f"vrai.evidence-report/{version}"
        if project(canonical(row), packet) != original:
            raise ValueError("envelope changed the portable claim")

    def reject(name: str, changed: dict, data: bytes = packet) -> None:
        try:
            project(canonical(changed), data)
        except ValueError:
            print("refused", name)
            return
        raise ValueError(f"issued a portable claim for {name}")

    for code, status in [(1, "violation"), (1, "required_violation"), (15, "unsupported"),
                         (15, "load_failure"), (15, "inconclusive"), (150, None)]:
        changed = deepcopy(row)
        changed["exit"] = code
        changed["evidence"]["conclusion"]["status"] = status
        reject(status or "evidence_failure", changed)
    for field in ("claims", "mandatory"):
        changed = deepcopy(row)
        changed["evidence"][field].pop()
        reject("dropped " + field, changed)
    reject("cached", dict(row, cached=True))
    reject("stale packet", row, packet + b"\n")


if __name__ == "__main__":
    cases(Path(sys.argv[1]))
