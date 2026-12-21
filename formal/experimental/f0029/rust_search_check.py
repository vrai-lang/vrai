"""Installed #585 checker. Its only input is the parent's private rust-run.json."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import re
import resource
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from typing import Literal

HERE = Path(__file__).resolve().parent
# Fixed and pinned by the installer. Neither packet data nor process
# environment can enable, disable or retry the isolated source path.
SOURCE_PROFILE = False
SOURCE = HERE / "front/source"
SOURCE_CONTRACT = "vrai.b0-source/1"
RECORDING_CONTRACT = "vrai.recording/1"
Route = Literal["instance", "family", "b0", "record"]
SOURCES = {"instance": HERE / "front", "family": HERE / "front/family",
           "b0": HERE / "front/b0", "record": HERE / "front/record"}
SUFFIX = {
    "instance": ("InstanceRustReaders", "InstanceRustInputs", "InstanceRustParts",
                 "InstanceRustProduction", "InstanceRustInventory"),
    "family": ("RustFamilyEstablished",),
    "b0": ("RustB0Established",),
    "record": ("RustRecordingEstablished",),
}
ENDPOINTS = {
    "RustSearchReadiness": (),
    "RustSearchKernel": ("Kernel.checked", "Kernel.Components.establish"),
    "InstanceRustInit": ("Kernel.sameInput",),
    "InstanceRustGraph": ("Kernel.accepted",),
    "InstanceRustReaders": ("Kernel.requestRead", "Kernel.readyForTranslation"),
    "InstanceRustInputs": ("Kernel.noGenerated", "Kernel.noEffects", "Kernel.reads"),
    "InstanceRustParts": ("Kernel.parts",),
    "InstanceRustProduction": ("Kernel.productionModel", "Kernel.translation"),
    "InstanceRustInventory": ("Kernel.claims", "Kernel.alignment", "Kernel.established"),
    "RustSearchInventory": ("Kernel.claimsOf", "Kernel.inventoryOf"),
    "RustSearchSweep": ("Kernel.Plain.acceptance",),
    "RustFamilyPacket": ("Kernel.Anchor.production", "Kernel.Anchor.candidate",
                         "Kernel.Anchor.recording", "Kernel.Anchor.attachFamily"),
    "RustFamilyInventory": ("Kernel.Anchor.alignment",),
    "RustFamilyEstablished": ("Kernel.established",),
    "RustSearchFront": ("Kernel.entered", "Kernel.sweep_accepts", "Kernel.recursion", "Kernel.finish"),
    "RustB0Established": ("Kernel.productionB0", "Kernel.eligibleB0", "Kernel.projections",
                          "Kernel.established"),
    "RustRecordingEstablished": ("Kernel.selected", "Kernel.recording", "Kernel.established"),
    "RustSearchVerify": ("Run.verified",),
}
# The candidate model is quoted by the consumer. This theorem proves the
# component facts for it. Only Run.verified can discharge Established.
ROWS = """
namespace F0029.RustSearch.Kernel
example : Components capture.1 capture.2.1 capture.2.2 := checked
run_cmd do
  IO.FS.writeFile "rows-imports.json" (importGraph (← Lean.getEnv)).compress
#eval IO.FS.writeFile "rows.json" (response capture.1 capture.2.2).compress
end F0029.RustSearch.Kernel
"""
FRONT = """
namespace F0029.RustSearch.Kernel
example (r : Bool) : ∃ s, _root_.Surface.Check.checkModel
    capture.1.graph capture.1.id.model r = .ok s := accepted r
"""
FAMILY_FRONT = """
namespace F0029.RustSearch.Kernel
example : ∃ s, _root_.Surface.Check.checkModel
    capture.1.graph capture.1.id.model false = .ok s := Plain.acceptance
example : ∃ s, Pipeline.Surface.Front.run capture.1.graph capture.1.id.model = .ok s := by
  obtain ⟨s,c⟩ := Induction.Run.components Anchor.size Anchor.positive
  exact ⟨s,Anchor.recording c⟩
"""
B0_FRONT = """
namespace F0029.RustSearch.Kernel
example : ∃ q a, B0.SpecB0 capture.1.graph capture.1.id.model q ∧ B0.Within B0.installed q ∧
    B0.elaborate capture.1.graph capture.1.id.model = .ok a ∧ B0.Built q a :=
  productionB0 Plain.acceptance eligibleB0
"""
RECORD_FRONT = """
namespace F0029.RustSearch.Kernel
example : B0.V1.route capture.1.graph capture.1.id.model = .ok .recording ∧
    CertifiedRun.continuationFree capture.1.program = true := selected
example : Established capture.1 capture.2.2 := established
"""
REPORT_FRONT = """
run_cmd do
  IO.FS.writeFile "front-imports.json" (importGraph (← Lean.getEnv)).compress
#eval IO.FS.writeFile "front.json" (response capture.1 capture.2.2).compress
end F0029.RustSearch.Kernel
"""
# The reviewed target remains intact. Reassert its precise type before
# projecting the very pair used in that theorem, never the proposed result.
AFTER = """
namespace F0029.RustSearch.Run
example : Established capture.1 capture.2 := verified
run_cmd do
  IO.FS.writeFile "verified-imports.json" (importGraph (← Lean.getEnv)).compress
#eval IO.FS.writeFile "verified.json" (response capture.1 capture.2).compress
end F0029.RustSearch.Run
"""


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def proof_route(model: str, graph: dict, proposed: bytes) -> Route:
    # This is dispatch only. The kernel checks B0 membership and the installed
    # bounds. A name shared with a legacy fixture cannot override this shape.
    require(model == json.loads(proposed)["model"], "model selection mismatch")
    files = graph["files"]
    if len(files) == 1:
        items = files[0]["ast"]["items"]
        if len(items) == 3 and sorted(k for item in items for k in item) == ["Impl", "Model", "Struct"]:
            return "b0"
    return "family" if model == "three_rms" else "instance"


def plan_for(route: Route) -> dict:
    path = HERE / "front.json" if route == "instance" else SOURCES[route] / "plan.json"
    return json.loads(path.read_bytes())


def imports(work: Path, filename: str, route: Route = "instance") -> None:
    expected = json.loads((HERE / "edges.json").read_bytes())
    if filename != "loaded.json":
        expected["RustSearchReadiness"] = ["RustSearchQuote"]
    if filename == "rows-imports.json":
        expected["RustSearchChunks"] = ["RustSearch"]
    if filename in ("front-imports.json", "verified-imports.json"):
        plan = plan_for(route)
        expected.update(plan["shared"])
        expected.update(plan["local"])
        # The main file is absent from its own import graph. The installed
        # kernel wrapper also imports the projection and import audit helpers.
        if filename == "front-imports.json":
            for leaf in SUFFIX[route]:
                del expected[leaf]
        expected["RustSearchKernel"] = ["RustSearchChunks", "RustSearchQuote", "RustSearchReadiness"]
    compiled_imports(work / filename, expected)


def compiled_imports(path: Path, expected: dict[str, list[str]]) -> None:
    def project(name: str) -> bool:
        return name.split(".")[0] not in {"Init", "Std", "Lean"}
    loaded = {}
    for name, deps in json.loads(path.read_bytes()):
        if project(name):
            require(name not in loaded, "duplicate compiled consumer import record")
            loaded[name] = sorted(set(filter(project, deps)))
    require(loaded == expected, "compiled consumer import closure mismatch")


def check(work: Path, leaf: str) -> None:
    lean, = (HERE / "tools").read_text().splitlines()
    cmd = [lean, "-j1", "-M16384", "-DwarningAsError=true", "-o", leaf + ".olean", leaf + ".lean"]
    start = monotonic()
    proc = subprocess.run(cmd, cwd=work, capture_output=True,
                          env={"LEAN_PATH": f"{work}:{HERE / 'modules'}"})
    audit_process(proc, leaf)
    peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"{leaf}: {monotonic() - start:.3f}s, peak so far "
          f"{peak * (1 if sys.platform == 'darwin' else 1024)} bytes", file=sys.stderr)


def audit_process(proc: subprocess.CompletedProcess[bytes], leaf: str) -> None:
    if proc.returncode:
        detail = (proc.stdout + proc.stderr)[-3000:].decode(errors="replace")
        raise ValueError(f"{leaf} exit {proc.returncode}: {detail}")
    require(not proc.stderr, "unexpected compiler diagnostics")
    require(b"sorryAx" not in proc.stdout, "unchecked declaration")
    for name in ENDPOINTS.get(leaf, ()):
        endpoint = f"'F0029.RustSearch.{name}'"
        lines = [line for line in proc.stdout.decode().splitlines() if endpoint in line]
        require(len(lines) == 1, "missing or repeated endpoint audit")
        report = re.fullmatch(re.escape(endpoint) + r" depends on axioms: \[([^\]]+)\]", lines[0])
        require(report is not None and set(report[1].split(", ")) <= {
            "propext", "Classical.choice", "Quot.sound"
        }, "unexpected endpoint audit")


def conclusion(work: Path, output: str, data: bytes, proposed: bytes, route: Route = "instance") -> bytes:
    imports(work, output + "-imports.json", route)
    require((work / "rust-run.json").read_bytes() == data, f"input changed during {output}")
    result = (work / (output + ".json")).read_bytes()
    require(result == proposed, f"{output} and proposed result disagree")
    return result


def proof(work: Path, leaf: str, after: str, output: str, data: bytes, proposed: bytes,
          route: Route = "instance") -> bytes:
    template = ((HERE if route == "instance" else SOURCES[route]) / (leaf + ".lean")).read_text()
    (work / (leaf + ".lean")).write_text("import RustSearchReadiness\n" + template + after)
    check(work, leaf)
    return conclusion(work, output, data, proposed, route)


def production(work: Path, data: bytes, proposed: bytes, *, grammar_excluded: bool = False) -> Route:
    packet = json.loads(data)
    model = packet["requested"]["model"]
    route = proof_route(model, packet["graph"], proposed)
    if grammar_excluded and route == "b0":
        route = "record"
    if route not in ("b0", "record"):
        # The legacy providers compare this separate projection with the packet.
        (work / "surface.json").write_text(json.dumps(packet["graph"], ensure_ascii=False,
                                                     separators=(",", ":")), encoding="utf-8")
        (work / "selection").write_text(model, encoding="utf-8")
    plan = plan_for(route)["local"]
    suffix = SUFFIX[route]
    require(tuple(plan)[-len(suffix):] == suffix, "missing production endpoint")
    report = {"b0": B0_FRONT, "record": RECORD_FRONT, "family": FAMILY_FRONT,
              "instance": FRONT}[route] + REPORT_FRONT
    source = SOURCES[route]
    for leaf in plan:
        if leaf == "RustSearchKernel":
            continue  # The already checked, capture-specific row theorem.
        path = leaf + ".lean"
        src = (source / path).read_text()
        (work / path).write_text(src + (report if leaf == suffix[0] else ""))
        check(work, leaf)
        if leaf == suffix[0]:
            conclusion(work, "front", data, proposed, route)
            print("both production checker passes proved", file=sys.stderr)
    return route


def readiness(work: Path, data: bytes) -> bytes:
    packet = work / "rust-run.json"
    packet.write_bytes(data)
    first = "RustSearchReadiness"
    (work / (first + ".lean")).write_bytes((HERE / (first + ".lean")).read_bytes())
    check(work, first)
    imports(work, "loaded.json")
    require(packet.read_bytes() == data, "input changed during readiness")
    return (work / "proposal.json").read_bytes()


def prove(work: Path, data: bytes, proposed: bytes, *, grammar_excluded: bool = False) -> dict:
    # Proof regression also runs on withheld captures. Only main issues a claim.
    print("executable premises passed, kernel check pending", file=sys.stderr)
    proof(work, "RustSearchKernel", ROWS, "rows", data, proposed)
    print("row theorem checked, production proof pending", file=sys.stderr)
    route = production(work, data, proposed, grammar_excluded=grammar_excluded)
    print("translation and alignment proved, final packet check pending", file=sys.stderr)
    return json.loads(proof(work, "RustSearchVerify", AFTER, "verified", data, proposed, route))


def verify(work: Path, data: bytes, *, grammar_excluded: bool = False) -> dict:
    proposed = readiness(work, data)
    require((work / "order").read_bytes() == b"eligible",
            "unsupported: nested action continuation (#608)")
    return prove(work, data, proposed, grammar_excluded=grammar_excluded)


def versioned(work: Path, data: bytes) -> dict:
    """Only an explicit grammar exclusion authorizes the legacy provider."""
    packet = work / "rust-run.json"
    packet.write_bytes(data)
    plan = json.loads((SOURCE / "plan.json").read_bytes())

    def compile_leaf(leaf: str) -> None:
        file = leaf + ".lean"
        (work / file).write_bytes((SOURCE / file).read_bytes())
        check(work, leaf)
        require(packet.read_bytes() == data, f"input changed during {leaf}")

    compile_leaf("B0V1Select")
    compiled_imports(work / "selection-imports.json", plan["selection"])
    route = (work / "route").read_text()
    if route == RECORDING_CONTRACT:
        result = verify(work, data, grammar_excluded=True)
        require((work / "route").read_text() == route, "recording contract changed")
        return dict(contract=RECORDING_CONTRACT, **result)

    require(route == SOURCE_CONTRACT, "unknown source contract")
    proposed = (work / "proposal.json").read_bytes()
    for name in ("B0V1Kernel", "RustSearchVerify", "B0V1Audit"):
        compile_leaf(name)
    compiled_imports(work / "verified-imports.json", plan["verified"])
    require((work / "contract").read_text() == route, "issuing theorem contract mismatch")
    result = (work / "verified.json").read_bytes()
    require(result == proposed, "source theorem and proposal disagree")
    return dict(contract=route, **json.loads(result))


def main() -> None:
    packet = Path("rust-run.json")
    claim = Path("claim.json")
    require(packet.is_file() and not packet.is_symlink() and not claim.exists(), "invalid stage")
    data = packet.read_bytes()
    with TemporaryDirectory(dir=packet.parent.resolve()) as folder:
        result = (versioned if SOURCE_PROFILE else verify)(Path(folder), data)
    require(packet.read_bytes() == data, "parent input changed")
    schema = "vrai.rust-search-claim/2" if SOURCE_PROFILE else "vrai.rust-search-claim/1"
    reply = dict(schema=schema, input=sha256(data).hexdigest(), **result)
    encoded = json.dumps(reply, separators=(",", ":")).encode()
    with claim.open("xb") as f:
        f.write(encoded)
    if SOURCE_PROFILE:
        print("issuing-contract", result["contract"], file=sys.stderr)
    print("claim-sha256", sha256(encoded).hexdigest(), file=sys.stderr)
    print("certified")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError) as error:
        sys.exit(str(error))
