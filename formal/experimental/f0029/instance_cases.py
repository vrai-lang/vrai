"""Bind the G4 instance proofs to the installed driver's finite and fixed packets."""

from __future__ import annotations

from pathlib import Path
import sys

from blind_evidence import export, request
from cohort_induction import installed_tools
from cohort_packet import verify_induction, verify_report
from cohort_sources import manifest
from driver import digest, encode, require
from driver_cases import check, contains, expect
from finite_cases import SPECS


def prepare(installation: Path, tools: dict, directory: Path, source: Path, model: str,
            states: int | None, *, finite_only: bool = False) -> None:
    safe = states is not None
    entry = source.name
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
    if safe:
        expect(len(finite["artifact"]["evidence"]["closure"]["states"]), states)
    else:
        failure = finite["artifact"]["evidence"]["failure"]
        expect(len(failure["trace"]), 2)
        expect(failure["reason"]["invariant"], dict(owner="Dial", member="low", occurrence=1, slot=1))

    directory.mkdir()
    (directory / "surface.json").write_bytes(encode(surface))
    (directory / "selection").write_text(model)
    (directory / "candidate.json").write_bytes(encode(finite["artifact"]))
    (directory / "finite.json").write_bytes(encode(finite))
    if finite_only:
        print(entry, model, "finite agreement only", flush=True)
        return

    fixed = check(cli, source, model, 0 if safe else 15, strategy="inductive")
    fixed_id = fixed["evidence"]["identity"]
    expect(fixed_id["tools"], tools)
    expect(fixed_id["graph"], identity["graph"])
    request(fixed, surface, case)
    if safe:
        verify_induction(fixed, surface)
        (directory / "subject.json").write_bytes(encode(fixed["artifact"]["subject"]))
    else:
        conclusion = fixed["evidence"]["conclusion"]
        expect(conclusion["status"], "inconclusive")
        contains(conclusion["obligation"], "InductionAdvance")

    (directory / "fixed.json").write_bytes(encode(fixed))


if __name__ == "__main__":
    installation, root = map(Path, sys.argv[1:])
    tools = installed_tools(installation)
    fixtures = Path(__file__).parent / "fixtures"
    prepare(installation, tools, root / "stable", fixtures / "dial.spock", "stable", 2)
    prepare(installation, tools, root / "broken", fixtures / "dial.spock", "broken", None)
    prepare(installation, tools, root / "routine", fixtures / "reading.spock", "routine", 2)
    cohort = manifest()
    for name, states, finite_only in [("tcommit", 34, False), ("two_phase", 288, True)]:
        source = SPECS / (name + ".spock")
        require(("specs/" + source.name, "three_rms") in cohort, "selection outside G2")
        prepare(installation, tools, root / name, source, "three_rms", states, finite_only=finite_only)
    require(tools == installed_tools(installation), "installation changed during test")
