"""Run the disclosed B0 controls through the installed strict CLI and the legacy reference.

Positive and negative controls outside the corpus: b0_safe, b0_bad and
continuation_free, in a fresh round, exactly as the frozen candidate handoff
reproduces them. Each source receipt is then fed unchanged to the legacy
reference, and the paired row is built by `pair`. Nothing here is a corpus result.
"""
from __future__ import annotations

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

MODELS = ("b0_safe", "b0_bad", "continuation_free")
EXPECT = {
    "b0_safe": ("vrai.b0-source/1", 0, 0),
    "b0_bad": ("vrai.b0-source/1", 12, 1),
    "continuation_free": ("vrai.recording/1", 0, 0),
}


def timed(cmd: list[str], cwd: Path | None = None, stdout=None, stderr=None) -> tuple[int, float, int]:
    start = time.monotonic()
    p = subprocess.Popen(cmd, cwd=cwd, stdout=stdout, stderr=stderr)
    _, status, usage = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    return p.returncode, round(time.monotonic() - start, 3), usage.ru_maxrss * 1024


def reference(root: Path, round_: Path, report: dict) -> dict:
    claim = report["claim"]
    h = claim["input"]
    if not re.fullmatch("[a-f0-9]{64}", h) or report["order"]["packet_sha256"] != h:
        return dict(status="no-source-receipt")
    found = sorted(root.glob(f"**/proofs/{h}/rust-run.json"))
    if len(found) != 1:
        return dict(status="packet-not-found", matches=len(found))
    data = found[0].read_bytes()
    if sha256(data).hexdigest() != h:
        return dict(status="packet-digest-mismatch")
    work = round_ / h
    work.mkdir()
    (work / "rust-run.json").write_bytes(data)
    manifests = sorted(root.glob("**/legacy/checker/manifest.json"))
    if len(manifests) != 1:
        return dict(status="legacy-checker-not-found", matches=len(manifests))
    checker = manifests[0].parent
    python = json.loads((checker / "manifest.json").read_bytes())["python"]
    rc, wall, peak = timed([python, "-IB", str(checker / "rust_search_check.py")], cwd=work,
                           stdout=(work / "stdout").open("wb"), stderr=(work / "stderr").open("wb"))
    (work / "exit").write_text(f"{rc}\n")
    out = dict(status="certified" if rc == 0 and (work / "stdout").read_bytes() == b"certified\n" else "failed",
               exit=rc, wall_s=wall, peak_bytes=peak)
    if out["status"] == "certified":
        raw = (work / "claim.json").read_bytes()
        out.update(claim=json.loads(raw), claim_bytes=len(raw))
    return out


def main(root: Path, fixtures: Path, round_: Path) -> int:
    (round_ / "reports").mkdir(parents=True)
    (round_ / "logs").mkdir()
    rows, bad = [], 0
    for model in MODELS:
        report, stderr = round_ / "reports" / f"{model}.json", round_ / "logs" / f"{model}.stderr"
        rc, wall, peak = timed([str(root / "install/spock"), "check", "--experimental-certified-run",
                                "--experimental-require-certification", str(fixtures / f"{model}.spock"),
                                "--model", model], stdout=report.open("xb"), stderr=stderr.open("xb"))
        (round_ / "logs" / f"{model}.exit").write_text(f"{rc}\n")
        doc = json.loads(report.read_bytes())
        contract, engine_exit, strict_exit = EXPECT[model]
        row = dict(model=model, strict_exit=rc, wall_s=wall, peak_bytes=peak, receipt_bytes=report.stat().st_size,
                   contract=doc.get("claim", {}).get("contract"), expected_contract=contract,
                   expected_strict_exit=strict_exit, report=doc)
        row["reference"] = reference(root, round_, doc) if contract == "vrai.b0-source/1" and rc in (0, 1) else None
        ok = rc == strict_exit and row["contract"] == contract
        bad += not ok
        row["as_expected"] = ok
        rows.append(row)
    (round_ / "controls.json").write_text(json.dumps(rows, indent=1, sort_keys=True) + "\n")
    print(json.dumps([{k: v for k, v in r.items() if k not in ("report", "reference")} for r in rows], indent=1))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])))
