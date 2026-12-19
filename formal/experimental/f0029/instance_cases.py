"""Bind the G4 instance proofs to the installed driver's finite and fixed packets."""

from pathlib import Path
import sys

from blind_evidence import export, request
from cohort_induction import installed_tools
from cohort_packet import verify_induction, verify_report
from driver import digest, encode, require
from driver_cases import check, contains, expect


def prepare(installation: Path, tools: dict, root: Path, entry: str, model: str, safe: bool) -> None:
    source = Path(__file__).parent / "fixtures" / entry
    files = {entry: source.read_bytes()}
    case = dict(entry=entry, model=model, files={entry: digest(files[entry])})
    cli = installation / "spock"
    finite = check(cli, source, model, 0 if safe else 1)
    expect(finite["strategy"], "finite")
    identity = finite["evidence"]["identity"]
    expect(identity["tools"], tools)
    surface = export(installation, files, case, identity["graph"])
    request(finite, surface, case)
    expect(finite["artifact"]["surface"], surface)
    expect(finite["artifact"]["selection"], model)
    verify_report(finite)

    fixed = check(cli, source, model, 0 if safe else 15, strategy="inductive")
    fixed_id = fixed["evidence"]["identity"]
    expect(fixed_id["tools"], tools)
    expect(fixed_id["graph"], identity["graph"])
    request(fixed, surface, case)
    if safe:
        expect(len(finite["artifact"]["evidence"]["closure"]["states"]), 2)
        verify_induction(fixed, surface)
    else:
        failure = finite["artifact"]["evidence"]["failure"]
        expect(len(failure["trace"]), 2)
        expect(failure["reason"]["invariant"], dict(owner="Dial", member="low", occurrence=1, slot=1))
        conclusion = fixed["evidence"]["conclusion"]
        expect(conclusion["status"], "inconclusive")
        contains(conclusion["obligation"], "InductionAdvance")

    directory = root / model
    directory.mkdir()
    (directory / "surface.json").write_bytes(encode(surface))
    (directory / "selection").write_text(model)
    (directory / "candidate.json").write_bytes(encode(finite["artifact"]))
    (directory / "finite.json").write_bytes(encode(finite))
    (directory / "fixed.json").write_bytes(encode(fixed))
    if safe:
        (directory / "subject.json").write_bytes(encode(fixed["artifact"]["subject"]))


if __name__ == "__main__":
    installation, root = map(Path, sys.argv[1:])
    tools = installed_tools(installation)
    prepare(installation, tools, root, "dial.spock", "stable", True)
    prepare(installation, tools, root, "dial.spock", "broken", False)
    prepare(installation, tools, root, "reading.spock", "routine", True)
    require(tools == installed_tools(installation), "installation changed during test")
