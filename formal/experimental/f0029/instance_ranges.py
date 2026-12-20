"""Installed finite packets on one unchanged graph with two range limits."""

from pathlib import Path
import sys

from blind_evidence import Snapshot, observe, request, wire
from cohort_induction import installed_tools
from cohort_packet import verify_induction, verify_report
from driver import decode, digest, encode, require
from driver_cases import check, expect
from instance_readers import stage


def capture(installation: Path, base: Path, root: Path) -> None:
    tools = installed_tools(installation)
    modules = base / "shared" / "modules"
    installed = installation / "proof-only" / "modules"
    for p in installed.rglob("*.olean"):
        name = p.relative_to(installed)
        require(p.read_bytes() == (modules / name).read_bytes(), f"different installed module {name}")
    source = Path(__file__).resolve().parent / "fixtures" / "guarded.spock"
    body = source.read_bytes()
    cli = installation / "spock"
    for model, code in [("guarded", 0), ("exposed", 1)]:
        case = dict(entry=source.name, model=model, files={source.name: digest(body)})
        result = check(cli, source, model, code)
        snapshot = Snapshot(dict(exit=code), {source.name: body}, wire(result))
        status, packet = observe(installation, tools, case, snapshot)
        require(packet is not None and status["strategy"] == "finite", "expected finite packet")
        q = decode(packet)["request"]
        surface = q["surface"]
        inventory = dict(invariants=[r["key"]["name"].split("::") for r in q["requests"]],
                         assumptions=q["assumptions"], constraints="constraints" in q["mandatory"],
                         deadlock="deadlock" in q["mandatory"])
        expect(inventory, dict(invariants=[["State", "positive"]], assumptions=[],
                               constraints=False, deadlock=True))
        directory = root / model
        stage(directory, encode(surface), model, inventory)
        candidate = directory / "candidate.json"
        candidate.write_bytes(encode(result["artifact"]))
        (directory / "finite.json").write_bytes(snapshot.stdout)
        if code == 0:
            expect(status["status"], "safe")
            expect(status["states"], 36)
            fixed = check(cli, source, model, 0, strategy="inductive")
            identity = fixed["evidence"]["identity"]
            expect(identity["graph"], status["graph"])
            expect(identity["tools"], tools)
            request(fixed, surface, case)
            verify_induction(fixed, surface)
            (directory / "subject.json").write_bytes(encode(fixed["artifact"]["subject"]))
            (directory / "fixed.json").write_bytes(wire(fixed))
        else:
            expect(status["status"], "required_violation")
            expect(status["failure"], "stepFault")
            expect(status["trace_states"], 1)
            replay = check(cli, source, model, 1, "--witness", str(candidate))
            verify_report(replay)
            expect(replay["evidence"]["identity"]["tools"], tools)
            expect(replay["evidence"]["identity"]["graph"], status["graph"])
            expect(replay["strategy"], "replay")
            expect(replay["artifact"], result["artifact"])
            expect(replay["evidence"]["conclusion"], result["evidence"]["conclusion"])
            (directory / "replay.json").write_bytes(wire(replay))
            check(cli, source, "guarded", 150, "--witness", str(candidate))
    expect((root / "guarded/surface.json").read_bytes(), (root / "exposed/surface.json").read_bytes())
    require(tools == installed_tools(installation), "installation changed during test")


if __name__ == "__main__":
    capture(*map(Path, sys.argv[1:]))
