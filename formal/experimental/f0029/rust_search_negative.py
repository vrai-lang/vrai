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
    family = work / "front" / "family"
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
    route = checker["proof_route"]
    graph = {"files": []}
    for name in ("one_proc", "two_procs", "three_rms"):
        proposed = json.dumps(dict(model=name)).encode()
        require(route(name, graph, proposed) == ("family" if name == "three_rms" else "instance"),
                "wrong proof selection")
        other = "one_proc" if name == "three_rms" else "three_rms"
        with rejected("different proof selection", "model selection mismatch"):
            route(other, graph, proposed)
    rows = {**json.loads((work / "edges.json").read_bytes()), **plan["shared"], **plan["local"]}
    rows["RustSearchReadiness"] = ["RustSearchQuote"]
    rows["RustSearchKernel"] = ["RustSearchReadiness", "RustSearchQuote", "RustSearchChunks"]
    audit = checker["imports"]
    for stage in ("verified", "front"):
        if stage == "front":
            del rows["RustFamilyEstablished"]
        path = work / (stage + "-imports.json")
        path.write_text(json.dumps(list(rows.items())))
        audit(work, path.name, "family")
        with rejected("family graph for Lost Update", "compiled consumer import"):
            audit(work, path.name, "instance")
        for missing in ("FamilyTail", "RustSearchInventory", "RustSearchSweep", "RustSearchChunks"):
            path.write_text(json.dumps([(k, v) for k, v in rows.items() if k != missing]))
            with rejected("missing " + missing, "compiled consumer import"):
                audit(work, path.name, "family")


def b0_cases(work: Path) -> None:
    checker = runpy.run_path(str(work / "rust_search_check.py"))
    require = STAGE["require"]
    plan = checker["plan_for"]("b0")
    single = (work / "RustSearchVerify.lean").read_bytes()
    b0 = (work / "front/b0/RustSearchVerify.lean").read_bytes()
    require(b0.startswith(b"import RustB0Established\n") and
            b0.partition(b"\n")[2] == single.partition(b"\n")[2], "changed B0 verifier body")
    for model in ("three_rms", "one_proc", "other"):
        for items in (["Model", "Impl", "Struct"], ["Impl", "Struct", "Model"]):
            graph = {"files": [{"ast": {"items": [{tag: {}} for tag in items]}}]}
            proposed = json.dumps(dict(model=model)).encode()
            require(checker["proof_route"](model, graph, proposed) == "b0", "name-dependent B0 route")
    rows = {**json.loads((work / "edges.json").read_bytes()), **plan["shared"], **plan["local"]}
    rows["RustSearchReadiness"] = ["RustSearchQuote"]
    rows["RustSearchKernel"] = ["RustSearchReadiness", "RustSearchQuote", "RustSearchChunks"]
    audit = checker["imports"]
    for stage in ("verified", "front"):
        if stage == "front":
            del rows["RustB0Established"]
        path = work / (stage + "-imports.json")
        path.write_text(json.dumps(list(rows.items())))
        audit(work, path.name, "b0")
        with rejected("B0 imports for family", "compiled consumer import"):
            audit(work, path.name, "family")
        for missing in ("B0Complete", "B0Guarantee", "RustSearchSweep", "RustSearchInventory"):
            path.write_text(json.dumps([(k, v) for k, v in rows.items() if k != missing]))
            with rejected("missing B0 dependency " + missing, "compiled consumer import"):
                audit(work, path.name, "b0")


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
                 "front/b0/plan.json", "front/b0/RustB0Established.lean", "front/b0/RustSearchVerify.lean",
                 "src/CertifiedRun/Driver.lean", "src/CertifiedRun/Order.lean",
                 "src/CertifiedRun/Transport.lean", "src/RustSearchInputs.lean",
                 "src/RustSearchValidation.lean", "src/RustSearchQuotation.lean",
                 "src/B0Complete.lean", "src/B0Guarantee.lean",
                 "front/family/plan.json", "front/family/ParametricInput.lean",
                 "front/family/FamilyTail.lean",
                 "front/family/RustFamilyEstablished.lean", "front/family/RustSearchVerify.lean",
                 "front/family/RustFamilyInventory.lean", "front/family/RustSearchSweep.lean",
                 "front/RustSearchInventory.lean", "src/RustSearchLinks.lean", "src/SemOutcome.lean",
                 "src/Surface/Check/Expr.lean", "src/Pipeline/Lowering/Check.lean",
                 "src/RustSearchChunks.lean", "edges.json"):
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
                audit(work, filename, "family")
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
        ("RustSearchFront", ["entered", "sweep_accepts", "recursion", "finish"]),
        ("RustRecordingEstablished", ["selected", "recording", "established"]),
        ("RustB0Established", ["productionB0", "eligibleB0", "projections", "established"]),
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


def versioned_cases(work: Path, base: dict[str, list[str]]) -> None:
    edges = STAGE["source_profile"](work, base)
    front = work / "front/source"
    plan = json.loads((front / "plan.json").read_bytes())
    require = STAGE["require"]
    checker = runpy.run_path(str(work / "rust_search_check.py"))
    require(checker["SOURCE_PROFILE"] and "RustSearchVerify" in plan["verified"] and
            "B0V1Kernel" in plan["verified"] and "RustSearchVerify" not in plan["selection"],
            "source installation lacks distinct selection and issuance")
    first, body = (front / "RustSearchVerify.lean").read_bytes().split(b"\n", 1)
    require(first == b"import B0V1Kernel" and
            body == (work / "RustSearchVerify.lean").read_bytes().partition(b"\n")[2],
            "isolated gate body changed")
    recording = work / "front/record"
    record_gate = (recording / "RustSearchVerify.lean").read_bytes()
    require(record_gate == b"import RustRecordingEstablished\n" + body,
            "recording gate body changed")
    record_plan = checker["plan_for"]("record")
    require("B0V1Route" in record_plan["shared"] and "RustB0Established" not in record_plan["local"]
            and list(record_plan["local"])[-1] == "RustRecordingEstablished",
            "recording requires the grammar exclusion, without B0 membership")
    pin = STAGE["SOURCE_PIN"]
    with rejected("legacy pin for source installation", "reviewed consumer sources differ"):
        STAGE["reviewed"](work)
    shared = [work / "src" / (name + ".lean") for name in edges if name not in base]
    for path in [*shared, *sorted(front.iterdir()), *sorted(recording.iterdir()),
                 work / "rust_search_check.py",
                 work / "src/CertifiedRun/Order.lean"]:
        data = path.read_bytes()
        try:
            path.write_bytes(data + b"\n")
            with rejected(f"changed isolated {path.relative_to(work)}", "reviewed consumer sources differ"):
                STAGE["reviewed"](work, pin)
        finally:
            path.write_bytes(data)
    STAGE["reviewed"](work, pin)
    graph = work / "isolated-imports.json"
    for stage, expected in plan.items():
        rows = list(expected.items())
        graph.write_text(json.dumps(rows))
        checker["compiled_imports"](graph, expected)
        for module in ("Pipeline.Surface.Tr.Full", "Pipeline.Surface.Verify"):
            graph.write_text(json.dumps([*rows, (module, [])]))
            with rejected(f"{stage} includes {module}", "compiled consumer import"):
                checker["compiled_imports"](graph, expected)


def main() -> None:
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        with TemporaryDirectory() as archive:
            base = STAGE["sources"](Path(archive), work)
        family_cases(work)
        b0_cases(work)
        source_cases(work)
        import_cases(work)
        conclusion_cases(work)
        process_cases(work)
        versioned_cases(work, base)


if __name__ == "__main__":
    main()
