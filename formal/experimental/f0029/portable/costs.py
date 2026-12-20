"""Summarize completed cohort runs from the external stock Lean monitor."""

import json
import math
from pathlib import Path
import sys


def measurements(root: Path, name: str, expected: int) -> list[dict]:
    rows = []
    lines = (root / f"{name}.log").read_text().splitlines()
    for line in lines:
        if line.startswith('{"exit":'):
            row = json.loads(line)
            if (row["mode"] != "direct" or row["exit"] != 0 or row["stop_reason"] is not None
                    or row["peak_bytes"] <= 0 or not math.isfinite(row["wall"]) or row["wall"] <= 0):
                raise ValueError(f"{name}: failed or invalid measurement")
            rows.append(row)
    if len(rows) != expected:
        raise ValueError(f"{name}: expected {expected} measurements, got {len(rows)}")
    if name != "base" and not any(line.startswith(f"verified {name}.spock ") for line in lines):
        raise ValueError(f"{name}: missing verification")
    return rows


def summarize(root: Path) -> None:
    base = measurements(root, "base", 2 + len((root / "base/base").read_text().splitlines()))
    common = sum(row["wall"] for row in base)
    print(f"base leaves={len(base)} wall_s={common:.2f} peak_bytes={max(r['peak_bytes'] for r in base)}")
    proofs = {}
    for name in ("publish", "tcommit", "bounded_publish"):
        verifier = root / name / "verifier"
        proofs[name] = {(module, (verifier / f"{module}.lean").read_bytes())
                        for module in (verifier / "proof").read_text().splitlines()}
    for name, modules in proofs.items():
        exclusive = modules.difference(*(other for key, other in proofs.items() if key != name))
        existing = sum(len(data.splitlines()) for _, data in exclusive)
        package = root / name
        verifier = package / "verifier"
        proof = measurements(root, name, 7 + len(modules))
        wall = sum(row["wall"] for row in proof)
        size = sum(path.stat().st_size for path in verifier.rglob("*") if path.is_file())
        lines = sum((verifier / f"Reviewed{part}.lean").read_bytes().count(b"\n")
                    for part in ("Input", "Endpoints"))
        report = (package / f"{name}.json").stat().st_size
        print(f"{name} report_bytes={report} verifier_bytes={size} policy_lines={lines} "
              f"exclusive_m8_lines={existing} leaves={len(proof)} proof_s={wall:.2f} final_check_s={proof[-1]['wall']:.2f} "
              f"cold_s={common + wall:.2f} peak_bytes={max(r['peak_bytes'] for r in base + proof)}")


if __name__ == "__main__":
    summarize(Path(sys.argv[1]))
