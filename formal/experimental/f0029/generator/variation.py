"""Installed development check on independently authored source bytes."""

from pathlib import Path
import sys

from blind import check_installation
from challenge.development import run
from challenge.trial import same_requests
from driver import decode, digest, require
from generator.acceptance import stage


def variation(host: Path, out: Path, source: Path, expected: str, model: str, carrier: str) -> None:
    require(digest(source.read_bytes()) == expected, "wrong variation digest")
    driver = host / "driver"
    lock = decode((host / "results" / "installation.json").read_bytes())
    check_installation(driver, lock)
    work = out / "variation"
    row = run(driver, lock["tools"], work, source, model, carrier, None)
    require(digest((work / "source" / source.name).read_bytes()) == expected, "variation changed")
    subject = row["artifact"]["subject"]
    require(row["exit"] == 0 and subject["deadlock"] is True and subject["anchor"] >= 2
            and not subject["inductive"] and not subject["assumptions"], "wrong variation scope")
    stage(work, row)
    same_requests(subject, model, decode((work / "check" / "surface.json").read_bytes()))
    check_installation(driver, lock)


if __name__ == "__main__":
    variation(*(Path(name).resolve(strict=True) for name in sys.argv[1:4]), *sys.argv[4:])
