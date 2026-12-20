"""Independent, build-free #585 controls. No search or Lean process runs here."""
from __future__ import annotations

from contextlib import contextmanager, redirect_stderr
from io import StringIO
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


def source_cases(work: Path) -> None:
    reviewed = STAGE["reviewed"]
    reviewed(work)
    for leaf in ("RustSearchKernel.lean", "RustSearchVerify.lean", "RustSearchReadiness.lean",
                 "rust_search_check.py", "front.json", "front/InstanceRustReaders.lean",
                 "front/InstanceRustInputs.lean", "front/InstanceRustParts.lean",
                 "front/InstanceRustProduction.lean", "front/InstanceRustInventory.lean",
                 "front/InstanceInput.lean", "front/InstanceRustGraph.lean", "src/FamilyLookups.lean",
                 "src/RustSearchLinks.lean", "src/SemOutcome.lean",
                 "src/Pipeline/Lowering/Check.lean", "edges.json"):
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
        if filename in ("front-imports.json", "verified-imports.json"):
            plan = json.loads((work / "front.json").read_bytes())
            rows.extend(plan["shared"].items())
            for name, deps in plan["local"].items():
                if filename == "front-imports.json" and name == "InstanceRustReaders":
                    break
                if name != "RustSearchKernel":
                    rows.append((name, deps))
            rows.append(("RustSearchKernel", ["RustSearchReadiness", "RustSearchQuote"]))
        path.write_text(json.dumps(rows))
        audit(work, filename)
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
    status = dict(mode="direct", exit=0, stop_reason=None, wall=0, peak_bytes=0)

    def read(code: int, output: str, leaf: str = "RustSearchVerify", **changes: object) -> None:
        record = json.dumps({**status, **changes}).encode()
        with redirect_stderr(StringIO()):
            audit(CompletedProcess([], code, output.encode(), record), leaf)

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
    for change in [dict(mode="slean-feedback"), dict(exit=1), dict(exit=False),
                   dict(stop_reason="CPU limit")]:
        with rejected(f"contradictory guard status {change}", "guard did not complete"):
            read(0, line, **change)
    if (work / "claim.json").exists():
        raise AssertionError("diagnostics issued a claim")


def main() -> None:
    with TemporaryDirectory(dir="/private/tmp") as tmp:
        work = Path(tmp)
        with TemporaryDirectory(dir="/private/tmp") as archive:
            STAGE["sources"](Path(archive), work)
        source_cases(work)
        import_cases(work)
        conclusion_cases(work)
        process_cases(work)


if __name__ == "__main__":
    main()
