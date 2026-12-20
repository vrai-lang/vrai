"""A one-guard barrier mutation. A booted peer can never still be Cold."""

from pathlib import Path
import sys

from blind import check_installation, command, invoke
from challenge.development import run
from driver import decode, encode, require
from driver_report import report_for
from generator.acceptance import CARRIER, FIXTURE, MODEL, stage


def create(root: Path) -> Path:
    original = (FIXTURE / "safe.spock").read_bytes()
    guard = b"require (self.phase == Boot && all y: Peer { y in self.booted });"
    blocked = b"require (self.phase == Boot && all y: Peer { y in self.booted && self.seat[y] == Cold });"
    require(original.count(guard) == 1, "expected one start guard")
    path = root / "deadlock.spock"
    with path.open("xb") as stream:
        stream.write(original.replace(guard, blocked))
    return path


def installed(host: Path, root: Path, path: Path) -> None:
    driver = host / "driver"
    lock = decode((host / "results" / "installation.json").read_bytes())
    check_installation(driver, lock)
    case = dict(entry=path.name, model=MODEL, carrier=CARRIER)
    family = root / "family"
    family.mkdir(mode=0o700)
    record = invoke(command(driver, root, case), root, family)
    (family / "record.json").write_bytes(encode(record))
    result = report_for((family / "stdout").read_bytes(), record["exit"], path.name, MODEL, "auto")
    conclusion = result["evidence"]["conclusion"]
    require(result["exit"] == 15 and result["strategy"] == "parametric"
            and result["evidence"]["domain"] == dict(positive_atoms=dict(carrier=CARRIER))
            and conclusion["status"] == "inconclusive" and "RecordStep" in conclusion["obligation"]
            and "case live" in conclusion["obligation"], "expected only an open progress obligation")
    print("Family progress open, no certificate", flush=True)
    out = root / "anchor"
    row = run(driver, lock["tools"], out, path, MODEL, None, None)
    reason = row["evidence"]["conclusion"]
    trace = row["artifact"]["evidence"]["failure"]["trace"]
    require(row["exit"] == 1 and reason["status"] == "required_violation"
            and reason["failure"] == "deadlock" and len(trace) == 3,
            "expected a reached deadlock after both peers boot")
    stage(out, row)
    check_installation(driver, lock)


if __name__ == "__main__":
    destination = Path(sys.argv[1]).resolve(strict=True)
    source = create(destination)
    if len(sys.argv) == 3:
        installed(Path(sys.argv[2]).resolve(strict=True), destination, source)
