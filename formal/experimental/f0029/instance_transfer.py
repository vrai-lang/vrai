"""Retain the installed packets consumed by the production transfer gate."""

from pathlib import Path
import sys

from blind_evidence import Snapshot, observe, wire
from cohort_induction import installed_tools
from driver import decode, digest, require
from driver_cases import check, expect
from finite_cases import SPECS
from instance_cases import prepare


def publish(installation: Path, tools: dict, directory: Path) -> None:
    source = Path(__file__).resolve().parent / "fixtures" / "publish.spock"
    model = "workers"
    body = source.read_bytes()
    prepare(installation, tools, directory, source, model, 4, finite_only=True)
    finite = decode((directory / "finite.json").read_bytes())
    family = check(installation / "spock", source, model, 0, "--family", "Worker")
    case = dict(entry=source.name, model=model, carrier="Worker", files={source.name: digest(body)})
    captured = Snapshot(dict(exit=0), {source.name: body}, wire(family))
    result, packet = observe(installation, tools, case, captured)
    expect(result["method"], "parametric_induction")
    expect(result["graph"], finite["evidence"]["identity"]["graph"])
    expect(family["artifact"]["subject"]["anchor"], 2)
    require(packet is not None, "missing family verification packet")
    expect(decode(packet)["request"]["surface"], finite["artifact"]["surface"])
    (directory / "family.json").write_bytes(captured.stdout)


if __name__ == "__main__":
    installation, root = map(Path, sys.argv[1:])
    tools = installed_tools(installation)
    prepare(installation, tools, root / "tcommit", SPECS / "tcommit.spock", "three_rms", 34)
    publish(installation, tools, root / "publish")
    require(tools == installed_tools(installation), "installation changed during test")
