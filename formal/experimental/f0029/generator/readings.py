"""Read retained development reports without launching either installation."""

from dataclasses import dataclass
from pathlib import Path
import sys

from blind_evidence import verify_proof
from cohort_packet import verify_report
from driver import decode, digest, encode, require
from driver_report import report_for


@dataclass(frozen=True)
class Reading:
    row: dict
    source: bytes
    wall: float

    def costs(self) -> str:
        phases = self.row["verification"]
        verify = sum(phase["wall"] for phase in phases)
        step = sum(phase["wall"] for phase in phases if phase["phase"] == "ParametricStep")
        peak = max(phase["peak_bytes"] for phase in phases) / 2**20
        return f"{self.wall:.2f} {verify:.2f} {step:.2f} {peak:.1f}"


def read(root: Path, name: str) -> Reading:
    work = root / name
    lock = decode((root / "installation.json").read_bytes())
    record = decode((work / "record.json").read_bytes())
    stdout = (work / "stdout").read_bytes()
    body = (work / "packet.json").read_bytes()
    packet = decode(body)
    request = packet["request"]
    model = request["identity"]["model"]
    entry = model["entry"]
    require(entry == name + ".spock" and digest(stdout) == record["stdout"]
            and digest((work / "stderr").read_bytes()) == record["stderr"], "changed capture")
    row = report_for(stdout, record["exit"], entry, model["binding"]["model"], "auto")
    evidence = row["evidence"]
    require(digest(body) == evidence["receipt"] and request["identity"] == evidence["identity"]
            and request["identity"]["tools"] == lock["tools"]
            and encode(packet["artifact"]) == encode(row["artifact"]), "wrong receipt binding")
    require(len(row["attempts"]) == 1, "unexpected retry")
    if row["strategy"] == "parametric":
        require(row["exit"] == 0 and row["selection_reason"] == "positive atom family",
                "expected automatic family proof")
        verify_proof(row, request)
    else:
        require(row["exit"] == 1 and row["strategy"] == "finite"
                and row["selection_reason"] == "fixed instance", "expected automatic finite replay")
        verify_report(row)
    return Reading(row, (work / "source" / entry).read_bytes(), record["wall_ns"] / 1e9)


def compare(name: str, old: Reading, new: Reading) -> None:
    a, b = old.row, new.row
    left, right = a["evidence"], b["evidence"]
    require(a["invocation"] != b["invocation"], f"{name}: reused invocation")
    require(old.source == new.source and left["identity"]["graph"] == right["identity"]["graph"],
            f"{name}: input changed")
    for key in ("domain", "claims", "mandatory", "method", "conclusion"):
        require(encode(left[key]) == encode(right[key]), f"{name}: changed {key}")
    require(left["identity"]["certification"] == right["identity"]["certification"]
            and encode(a["artifact"]) == encode(b["artifact"]), f"{name}: changed guarantee or proof")


if __name__ == "__main__":
    root = Path(sys.argv[1])
    before = Path(sys.argv[2]) if sys.argv[2] else None
    print("case run elapsed_s verify_s step_s verifier_peak_MiB")
    cohort = ("publish", "bounded_publish", "tcommit", "prepared", "premature")
    for case in cohort if (root / "publish").is_dir() else ("safe", "mutant"):
        current = read(root, case)
        if before:
            baseline = read(before, case)
            compare(case, baseline, current)
            print(case, "before", baseline.costs())
        print(case, "current", current.costs())
