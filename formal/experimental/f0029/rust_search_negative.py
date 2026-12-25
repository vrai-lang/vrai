"""Independent, build-free #585 controls. No search or Lean process runs here."""
from __future__ import annotations

from contextlib import contextmanager
import json
from pathlib import Path
import runpy
import shutil
from subprocess import CompletedProcess
from tempfile import TemporaryDirectory
from typing import Iterator

HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE / "rust_search_stage.py"))


@contextmanager
def rejected(label: str, reason: str) -> Iterator[None]:
    try:
        yield
    except ValueError as error:
        if reason not in str(error):
            raise AssertionError(f"{label}: unexpected failure {error}") from error
        print(f"rejected {label}")
    else:
        raise AssertionError(f"accepted {label}")


def family_cases(work: Path) -> None:
    require = STAGE["require"]
    family = work.resolve() / "front" / "family"
    require((family / "plan.json").is_file(), "no installed tcommit production proof")
    plan = json.loads((family / "plan.json").read_bytes())
    require(list(plan["local"])[-1] == "RustFamilyEstablished" and
            {"RustSearchSweep", "RustSearchInventory", "FamilyAcceptedFull",
             "RustFamilyInventory"} <= plan["local"].keys(), "incomplete family proof")
    single = (work / "RustSearchVerify.lean").read_bytes()
    fixed = (family / "RustSearchVerify.lean").read_bytes()
    require(fixed.startswith(b"import RustFamilyEstablished\n") and
            fixed.partition(b"\n")[2] == single.partition(b"\n")[2], "changed verifier body")
    checker = runpy.run_path(str(work / "rust_search_check.py"))
    route = checker["proof_plan"]
    for name in ("one_proc", "two_procs", "three_rms"):
        packet = dict(requested=dict(model=name), program=dict(model=dict(deadlock=False)))
        require(route(packet) == (family if name == "three_rms" else None), "wrong proof selection")
        other = "one_proc" if name == "three_rms" else "three_rms"
        with rejected("different proof selection", "model selection mismatch"):
            checker["production"](work, json.dumps(packet).encode(), json.dumps(dict(model=other)).encode(),
                                  route(packet))
        packet["program"]["model"]["deadlock"] = True
        with rejected(f"enabled {name} as scalar", "unsupported deadlock-enabled"):
            route(packet)
    scalar = checker["SCALAR"]
    identity = dict(model="mc", entry="two_phase_handshake.spock", graph="0" * 64)
    packet = dict(requested=identity, program=dict(model=dict(deadlock=True)), graph={})
    with rejected("unreviewed enabled source", "unsupported deadlock-enabled"):
        route(packet)
    identity["graph"] = "01e3a918d72418073999f6de43118e6bd88e8963c5f038a7f76b8e8bd3e5fe39"
    with rejected("changed export under reviewed source identity", "unexpected handshake export"):
        route(packet)
    packet.update(kind="deadlock", exit=11)
    identity.update(model="halt", entry="halt.spock")
    with rejected("handshake for halt", "unsupported mandatory replay"):
        route(packet)
    identity["graph"] = "04c854c50fc54ac70ed7711118fe5342227097e23e703e29516217c8eda63e00"
    with rejected("predicate for halt", "unsupported mandatory replay"):
        route(dict(packet, kind="invariant", exit=12))
    with rejected("wrong halt export", "unexpected halt export"):
        route(packet)
    plan2 = checker["plan_for"](scalar)
    require(list(plan2["local"])[-1] == "RustScalarEstablished", "missing scalar endpoint")
    rows = {**json.loads((work / "edges.json").read_bytes()), **plan["shared"], **plan["local"]}
    rows["RustSearchReadiness"] = ["RustSearchQuote"]
    rows["RustSearchKernel"] = ["RustSearchReadiness", "RustSearchQuote", "RustSearchChunks"]
    audit = checker["imports"]
    for stage in ("verified", "front"):
        if stage == "front":
            del rows["RustFamilyEstablished"]
        path = work / (stage + "-imports.json")
        path.write_text(json.dumps(list(rows.items())))
        audit(work, path.name, family)
        with rejected("family graph for scalar", "compiled consumer import"):
            audit(work, path.name, scalar)
        with rejected("family graph for Lost Update", "compiled consumer import"):
            audit(work, path.name, False)
        for missing in ("FamilyTail", "RustSearchInventory", "RustSearchSweep", "RustSearchChunks"):
            path.write_text(json.dumps([(k, v) for k, v in rows.items() if k != missing]))
            with rejected("missing " + missing, "compiled consumer import"):
                audit(work, path.name, family)


def source_cases(work: Path) -> None:
    reviewed = STAGE["reviewed"]
    reviewed(work)
    costs = runpy.run_path(str(HERE.parents[2] / "ci/experimental/f0029/row_cost.py"))
    probes = costs["probes"]((work / "RustSearchKernel.lean").read_text())
    missing = probes["CostMissing"]
    if (len(probes) != 10 or "theorem missingEvidence :" not in missing or
            "theorem checked :" in missing or "theorem missingPredicates :" in missing):
        raise AssertionError("expected ten isolated probes including the empty-evidence test")
    for leaf in ("RustSearchKernel.lean", "RustSearchVerify.lean", "RustSearchReadiness.lean",
                 "rust_search_check.py", "front.json", "front/InstanceRustReaders.lean",
                 "front/InstanceRustInputs.lean", "front/InstanceRustParts.lean",
                 "front/InstanceRustProduction.lean", "front/InstanceRustInventory.lean",
                 "front/InstanceInput.lean", "front/InstanceRustGraph.lean", "src/FamilyLookups.lean",
                 "front/family/plan.json", "front/family/ParametricInput.lean",
                 "front/family/FamilyTail.lean",
                 "front/family/RustFamilyEstablished.lean", "front/family/RustSearchVerify.lean",
                 "front/family/RustFamilyInventory.lean", "front/family/RustSearchSweep.lean",
                 "front/RustSearchInventory.lean", "src/RustSearchLinks.lean", "src/SemOutcome.lean",
                 "src/Surface/Check/Expr.lean", "src/Pipeline/Lowering/Check.lean",
                 "front/scalar/plan.json", "front/scalar/RustSearchVerify.lean",
                 "front/scalar/RustScalarFront.lean", "front/scalar/RustScalarAlign.lean",
                 "front/scalar/RustScalarEstablished.lean", "src/RustSearchPacket.lean",
                 "src/RustSearch.lean", "src/RustSearchIR.lean",
                 "src/CertifiedRun/Driver.lean", "src/RustSearchChunks.lean", "edges.json"):
        file = work / leaf
        original = file.read_bytes()
        file.write_bytes(b"import RustSearchQuote\n" if leaf.endswith(".lean") else b"{}\n")
        try:
            with rejected(f"substituted {leaf}", "reviewed consumer sources differ"):
                reviewed(work)
        finally:
            file.write_bytes(original)
    reviewed(work)


def import_cases(work: Path) -> None:
    audit = runpy.run_path(str(work / "rust_search_check.py"))["imports"]
    edges = json.loads((work / "edges.json").read_bytes())
    fixture = "Pipeline.Surface.GenG.LostUpdate"
    for filename in ("loaded.json", "rows-imports.json", "front-imports.json", "verified-imports.json"):
        path = work / filename
        rows = list(edges.items())
        if filename != "loaded.json":
            rows.append(("RustSearchReadiness", ["RustSearchQuote"]))
        if filename == "rows-imports.json":
            rows.append(("RustSearchChunks", ["RustSearch"]))
        if filename in ("front-imports.json", "verified-imports.json"):
            plan = json.loads((work / "front.json").read_bytes())
            rows.extend(plan["shared"].items())
            for name, deps in plan["local"].items():
                if filename == "front-imports.json" and name == "InstanceRustReaders":
                    break
                if name != "RustSearchKernel":
                    rows.append((name, deps))
            rows.append(("RustSearchKernel", ["RustSearchReadiness", "RustSearchQuote", "RustSearchChunks"]))
        path.write_text(json.dumps(rows))
        audit(work, filename)
        if filename != "loaded.json":
            path.write_text(json.dumps([(k, v) for k, v in rows if k != "RustSearchChunks"]))
            with rejected(filename + " missing chunks", "compiled consumer import"):
                audit(work, filename)
            path.write_text(json.dumps(rows))
        if filename in ("front-imports.json", "verified-imports.json"):
            with rejected("Lost Update graph for family", "compiled consumer import"):
                audit(work, filename, work.resolve() / "front/family")
        for label, changed in [
            ("lost module", rows[1:]),
            ("fixture module", [*rows, (fixture, [])]),
            ("probe edge", [(rows[0][0], ["RustSearchProbes"]), *rows[1:]]),
            ("shadowed edge", [(rows[0][0], [fixture]), *rows]),
            ("unexpected instance", [*rows, ("InstanceInput", [])]),
        ]:
            path.write_text(json.dumps(changed))
            with rejected(f"{path.name} {label}", "compiled consumer import"):
                audit(work, filename)
        path.write_text(json.dumps(rows))
    verified = work / "verified-imports.json"
    original = verified.read_bytes()
    for name in ("rows", "front"):
        shutil.copyfile(work / (name + "-imports.json"), verified)
        with rejected(f"{name} imports for final proof", "compiled consumer import"):
            audit(work, verified.name)
    verified.write_bytes(original)


def conclusion_cases(installation: Path) -> None:
    read = runpy.run_path(str(installation / "rust_search_check.py"))["conclusion"]
    work = installation / "output"
    work.mkdir()
    data = b"retained input"
    packet = work / "rust-run.json"
    result = dict(kind="invariant", occurrence=0, slot=0, traceStates=5,
                  name="State::no_lost_update")
    proposal = dict(model="two_procs", run="fresh", result=result)
    expected = json.dumps(proposal).encode()
    for stage in ("rows", "front", "verified"):
        imports = stage + "-imports.json"
        shutil.copyfile(installation / imports, work / imports)
        output = work / (stage + ".json")
        packet.write_bytes(data)
        output.write_bytes(expected)
        read(work, stage, data, expected)
        for label, changed in [
            ("run", dict(proposal, run="stale")),
            ("model", dict(proposal, model="one_proc")),
            ("occurrence", dict(proposal, result=dict(result, occurrence=1))),
            ("slot", dict(proposal, result=dict(result, slot=1))),
            ("trace", dict(proposal, result=dict(result, traceStates=4))),
        ]:
            output.write_text(json.dumps(changed))
            with rejected(f"{stage} changed {label}", "proposed result disagree"):
                read(work, stage, data, expected)
        output.write_bytes(expected)
        packet.write_bytes(data + b"\n")
        with rejected(f"{stage} changed input", "input changed"):
            read(work, stage, data, expected)


def process_cases(work: Path) -> None:
    # Feed only the diagnostic reader. These records cannot run a verifier
    # or create a candidate, a claim, or a certification marker.
    audit = runpy.run_path(str(work / "rust_search_check.py"))["audit_process"]
    endpoint = "'F0029.RustSearch.Run.verified'"
    line = endpoint + " depends on axioms: [propext, Classical.choice, Quot.sound]"

    def read(code: int, output: str, leaf: str = "RustSearchVerify", stderr: bytes = b"") -> None:
        audit(CompletedProcess([], code, output.encode(), stderr), leaf)

    read(0, line)
    checked = line.replace("Run.verified", "Kernel.checked")
    bridge = line.replace("Run.verified", "Kernel.Components.establish")
    both = checked + "\n" + bridge
    read(0, both, "RustSearchKernel")
    for label, output in [("missing row proof", bridge), ("missing bridge", checked),
                          ("final proof for rows", line), ("duplicate row proof", both + "\n" + checked)]:
        with rejected(label, "missing or repeated"):
            read(0, output, "RustSearchKernel")
    with rejected("components without production proof", "missing or repeated"):
        read(0, both)
    with rejected("untrusted row proof", "unexpected endpoint"):
        read(0, both.replace("propext", "other", 1), "RustSearchKernel")
    for leaf, names in [
        ("InstanceRustInit", ["sameInput"]),
        ("InstanceRustGraph", ["accepted"]),
        ("InstanceRustReaders", ["readyForTranslation", "requestRead"]),
        ("InstanceRustInputs", ["noGenerated", "noEffects", "reads"]),
        ("InstanceRustParts", ["parts"]),
        ("InstanceRustProduction", ["productionModel", "translation"]),
        ("InstanceRustInventory", ["claims", "alignment", "established"]),
        ("RustSearchInventory", ["claimsOf", "inventoryOf"]),
        ("RustSearchSweep", ["Plain.acceptance"]),
        ("RustFamilyPacket", ["Anchor.production", "Anchor.candidate", "Anchor.recording",
                              "Anchor.attachFamily"]),
        ("RustFamilyInventory", ["Anchor.alignment"]),
        ("RustFamilyEstablished", ["established"]),
        ("RustScalarFront", ["Scalar.accepted"]),
        ("RustScalarAlign", ["Scalar.ok"]),
        ("RustScalarEstablished", ["established"]),
    ]:
        lines = [line.replace("Run.verified", "Kernel." + name) for name in names]
        read(0, "\n".join(lines), leaf)
        for name, missing in zip(names, lines):
            with rejected(f"missing {name}", "missing or repeated"):
                read(0, "\n".join([both, *(item for item in lines if item != missing)]), leaf)
        with rejected(f"{leaf} without full production proof", "missing or repeated"):
            read(0, "\n".join(lines))
    for label, code, output, reason in [
        ("killed proof", -9, line, "exit -9"),
        ("failed proof", 1, line, "exit 1"),
        ("missing endpoint", 0, "", "missing or repeated"),
        ("duplicate endpoint", 0, line + "\n" + line, "missing or repeated"),
        ("endpoint mentioned in diagnostic", 0, "error: " + line, "unexpected endpoint"),
        ("nonstandard axiom", 0, line.replace("propext", "other"), "unexpected endpoint"),
        ("unchecked proof", 0, line.replace("propext", "sorryAx"), "unchecked declaration"),
    ]:
        with rejected(label, reason):
            read(code, output)
    with rejected("diagnostics despite success", "unexpected compiler"):
        read(0, line, stderr=b"error")
    if (work / "claim.json").exists():
        raise AssertionError("diagnostics issued a claim")


def main() -> None:
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        with TemporaryDirectory() as archive:
            STAGE["sources"](Path(archive), work)
        family_cases(work)
        source_cases(work)
        import_cases(work)
        conclusion_cases(work)
        process_cases(work)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        STAGE["source_profile"](work, STAGE["sources"](work, work))
        for item in ("src/RustSearchPacket.lean", "front/source/plan.json",
                     "front/source/B0V1Preflight.lean", "front/record/RustRecordingEstablished.lean"):
            path = work / item
            original = path.read_bytes()
            path.write_bytes(original + b" ")
            with rejected(f"changed {item}", "reviewed consumer sources differ"):
                STAGE["reviewed"](work, STAGE["SOURCE_PIN"])
            path.write_bytes(original)


if __name__ == "__main__":
    main()
