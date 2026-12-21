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

import pairing

MODELS = ("b0_safe", "b0_bad", "continuation_free")
EXPECT = {
    "b0_safe": ("vrai.b0-source/1", 0, 0),
    "b0_bad": ("vrai.b0-source/1", 12, 1),
    "continuation_free": ("vrai.recording/1", 0, 0),
}


def timed(cmd: list[str], cwd: Path | None = None, stdout=None, stderr=None, env=None,
          watch: Path | None = None) -> tuple[int, float, int, dict[str, bytes]]:
    """Run once. When `watch` is given, copy every rust-run.json the child stages there, byte for byte."""
    start = time.monotonic()
    p = subprocess.Popen(cmd, cwd=cwd, stdout=stdout, stderr=stderr, env=env)
    seen: dict[str, bytes] = {}
    while True:
        done, status, usage = os.wait4(p.pid, os.WNOHANG)
        if watch is not None:
            for f in watch.glob("*/rust-run.json"):
                try:
                    data = f.read_bytes()
                except OSError:
                    continue
                if data:
                    seen.setdefault(sha256(data).hexdigest(), data)
        if done:
            break
        time.sleep(0.002)
    code = os.waitstatus_to_exitcode(status)
    return code, round(time.monotonic() - start, 3), usage.ru_maxrss * 1024, seen


def reference(checker: Path, round_: Path, report: dict, packets: dict[str, bytes]) -> dict:
    claim = report["claim"]
    h = claim["input"]
    if not re.fullmatch("[a-f0-9]{64}", h) or report["order"]["packet_sha256"] != h:
        return dict(status="no-source-receipt")
    data = packets.get(h)
    if data is None:
        return dict(status="packet-not-captured", staged=sorted(packets))
    work = round_ / h
    work.mkdir()
    (work / "rust-run.json").write_bytes(data)
    python = json.loads((checker / "manifest.json").read_bytes())["python"]
    rc, wall, peak, _ = timed([python, "-IB", str(checker / "rust_search_check.py")], cwd=work,
                           stdout=(work / "stdout").open("wb"), stderr=(work / "stderr").open("wb"))
    (work / "exit").write_text(f"{rc}\n")
    out = dict(status="certified" if rc == 0 and (work / "stdout").read_bytes() == b"certified\n" else "failed",
               exit=rc, wall_s=wall, peak_bytes=peak)
    if out["status"] == "certified":
        raw = (work / "claim.json").read_bytes()
        out.update(claim=json.loads(raw), claim_bytes=len(raw))
    return out


def main(root: Path, fixtures: Path, round_: Path, checker: Path) -> int:
    (round_ / "reports").mkdir(parents=True)
    (round_ / "logs").mkdir()
    rows, bad = [], 0
    for model in MODELS:
        report, stderr = round_ / "reports" / f"{model}.json", round_ / "logs" / f"{model}.stderr"
        stage = round_ / "tmp" / model
        stage.mkdir(parents=True)
        rc, wall, peak, packets = timed(
            [str(root / "install/spock"), "check", "--experimental-certified-run",
             "--experimental-require-certification", str(fixtures / f"{model}.spock"), "--model", model],
            stdout=report.open("xb"), stderr=stderr.open("xb"), env=dict(os.environ, TMPDIR=str(stage)), watch=stage)
        (round_ / "logs" / f"{model}.exit").write_text(f"{rc}\n")
        doc = json.loads(report.read_bytes())
        contract, engine_exit, strict_exit = EXPECT[model]
        row = dict(model=model, strict_exit=rc, wall_s=wall, peak_bytes=peak, receipt_bytes=report.stat().st_size,
                   contract=doc.get("claim", {}).get("contract"), expected_contract=contract,
                   expected_strict_exit=strict_exit, report=doc)
        row["reference"] = reference(checker, round_, doc, packets) if contract == "vrai.b0-source/1" and rc in (0, 1) else None
        if row["reference"] is not None:
            row["pair"] = pairing.pair(doc, rc, row["reference"], wall, peak, report.stat().st_size)
        ok = rc == strict_exit and row["contract"] == contract
        bad += not ok
        row["as_expected"] = ok
        rows.append(row)
    (round_ / "controls.json").write_text(json.dumps(rows, indent=1, sort_keys=True) + "\n")
    print(json.dumps([{k: v for k, v in r.items() if k not in ("report", "reference")} for r in rows], indent=1))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(*map(Path, sys.argv[1:5])))
