"""Require the installed CLI to fail closed on a broken realization proof."""
from pathlib import Path
import sys

from blind import command, invoke
from cohort_induction import installed_tools
from driver import decode, digest, encode, require
from driver_report import report_for

LOCKAGE = "e82112ec9e5979ea8a87b7a33c1b5c94619ebfa12139aa4027efe1feecef7312"


def reject(drivers: Path, source: Path) -> None:
    broken = drivers / "broken"
    tools = decode((drivers / "tools.json").read_bytes())["broken"]
    require(installed_tools(broken) == tools, "changed negative installation")
    require(digest(source.read_bytes()) == LOCKAGE, "changed lockage")
    work = drivers / "rejection"
    work.mkdir(mode=0o700)
    folder = work / "source"
    folder.mkdir(mode=0o700)
    (folder / source.name).write_bytes(source.read_bytes())
    case = dict(entry=source.name, model="lockage", carrier="Boat")
    record = invoke(command(broken, folder, case), folder, work)
    (work / "record.json").write_bytes(encode(record))
    check_rejection(drivers, source)


def check_rejection(drivers: Path, source: Path) -> None:
    """Read the isolated negative run without attempting another verification."""
    broken = drivers / "broken"
    tools = decode((drivers / "tools.json").read_bytes())["broken"]
    work = drivers / "rejection"
    folder = work / "source"
    case = dict(entry=source.name, model="lockage", carrier="Boat")
    record = decode((work / "record.json").read_bytes())
    stdout = (work / "stdout").read_bytes()
    require(record["command"] == command(broken, folder, case)
            and digest((folder / source.name).read_bytes()) == LOCKAGE
            and record["stdout"] == digest(stdout)
            and record["stderr"] == digest((work / "stderr").read_bytes()), "changed rejection capture")
    row = report_for(stdout, record["exit"], source.name, "lockage", "auto")
    require_rejection(row)
    require(installed_tools(broken) == tools, "negative installation drift")
    print("PASS inverted realization rejected, no certificate or backing", record["wall_ns"] / 1e9)


def require_rejection(row: dict) -> None:
    require(row["exit"] == 150 and row["strategy"] == "parametric" and len(row["attempts"]) == 1
            and "ReceiptRealized exit 1" in row["error"]
            and "unchecked proof or unapproved axiom for F0029.Bridge.Generated.realized" in row["error"]
            and all(k not in row for k in ("artifact", "evidence", "verification", "backing")),
            f"expected realization rejection without receipt, label or fallback: {row.get('error')}")


if __name__ == "__main__":
    reject(*(Path(arg).resolve(strict=True) for arg in sys.argv[1:]))
