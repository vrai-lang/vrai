"""Installed #585 checker. Its only input is the parent's private rust-run.json."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "front/source"
RECORD = HERE / "front/record"
SOURCE_CONTRACT = "vrai.b0-source/1"
RECORDING_CONTRACT = "vrai.recording/1"
DEADLOCK_CONTRACT = "vrai.deadlock/1"
FAMILY = HERE / "front/family"
SCALAR = HERE / "front/scalar"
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
    "RustScalarFront": ("Kernel.Scalar.accepted",),
    "RustScalarAlign": ("Kernel.Scalar.ok",),
    "RustScalarEstablished": ("Kernel.established",),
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
SCALAR_FRONT = """
namespace F0029.RustSearch.Kernel
example : ∃ s, _root_.Surface.Check.checkModel
    capture.1.graph capture.1.id.model false = .ok s := Plain.acceptance
example : Pipeline.Surface.Front.run capture.1.graph capture.1.id.model = .ok Scalar.finalState :=
  Scalar.accepted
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


def proof_plan(packet: dict) -> Path | None:
    # Eligibility only. The endpoint must still prove the full packet.
    identity = packet["requested"]
    model = identity["model"]
    enabled = packet["program"]["model"]["deadlock"]
    require(type(enabled) is bool, "invalid deadlock policy")
    if enabled and model == "halt":
        require(identity["entry"] == "halt.spock" and
                identity["graph"] == "04c854c50fc54ac70ed7711118fe5342227097e23e703e29516217c8eda63e00" and
                packet["kind"] == "deadlock" and packet["exit"] == 11,
                "unsupported mandatory replay")
        graph = json.dumps(packet["graph"], sort_keys=True, separators=(",", ":")).encode()
        require(sha256(graph).hexdigest() ==
                "95bba1c1baa394e2ff8177058378499988ea3196e00dbd2d446615c32e314bd6",
                "unexpected halt export")
        return SCALAR
    if enabled:
        require(model == "mc" and identity["entry"] == "two_phase_handshake.spock" and
                identity["graph"] == "01e3a918d72418073999f6de43118e6bd88e8963c5f038a7f76b8e8bd3e5fe39",
                "unsupported deadlock-enabled source or selection")
        graph = json.dumps(packet["graph"], sort_keys=True, separators=(",", ":")).encode()
        require(sha256(graph).hexdigest() ==
                "3c11865202142c9038de3c9d679747a8e5648bfb92e70c4ef2cc1339e2bac2f8",
                "unexpected handshake export")
        return SCALAR
    if SOURCE.is_dir():
        files = packet["graph"]["files"]
        if len(files) == 1:
            items = files[0]["ast"]["items"]
            if len(items) == 3 and sorted(k for item in items for k in item) == ["Impl", "Model", "Struct"]:
                return RECORD
    return FAMILY if model == "three_rms" else None


def plan_for(route: Path | None) -> dict:
    return json.loads((route / "plan.json" if route else HERE / "front.json").read_bytes())


def imports(work: Path, filename: str, route: Path | None = None) -> None:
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
            leaves = (("RustRecordingEstablished",) if route == RECORD else
                      ("RustScalarEstablished",) if route == SCALAR else
                      ("RustFamilyEstablished",) if route == FAMILY else
                      ("InstanceRustReaders", "InstanceRustInputs", "InstanceRustParts",
                       "InstanceRustProduction", "InstanceRustInventory"))
            for leaf in leaves:
                del expected[leaf]
        expected["RustSearchKernel"] = ["RustSearchChunks", "RustSearchQuote", "RustSearchReadiness"]
    compiled_imports(work / filename, expected)


def compiled_imports(path: Path, expected: dict) -> None:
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


def conclusion(work: Path, output: str, data: bytes, proposed: bytes, route: Path | None = None) -> bytes:
    imports(work, output + "-imports.json", route)
    require((work / "rust-run.json").read_bytes() == data, f"input changed during {output}")
    result = (work / (output + ".json")).read_bytes()
    require(result == proposed, f"{output} and proposed result disagree")
    return result


def proof(work: Path, leaf: str, after: str, output: str, data: bytes, proposed: bytes,
          route: Path | None = None) -> bytes:
    template = ((route or HERE) / (leaf + ".lean")).read_text()
    (work / (leaf + ".lean")).write_text("import RustSearchReadiness\n" + template + after)
    check(work, leaf)
    return conclusion(work, output, data, proposed, route)


def production(work: Path, data: bytes, proposed: bytes, route: Path | None) -> None:
    # InstanceInput or InductionSelect reads this projection. Kernel.sameInput
    # or Kernel.Anchor.selected proves equality with the packet's own pair.
    packet = json.loads(data)
    require(packet["requested"]["model"] == json.loads(proposed)["model"], "model selection mismatch")
    (work / "surface.json").write_text(json.dumps(packet["graph"], ensure_ascii=False,
                                                 separators=(",", ":")), encoding="utf-8")
    (work / "selection").write_text(packet["requested"]["model"], encoding="utf-8")
    plan = plan_for(route)["local"]
    suffix = (["RustRecordingEstablished"] if route == RECORD else
              ["RustScalarEstablished"] if route == SCALAR else
              ["RustFamilyEstablished"] if route == FAMILY else
              ["InstanceRustReaders", "InstanceRustInputs", "InstanceRustParts",
               "InstanceRustProduction", "InstanceRustInventory"])
    require(list(plan)[-len(suffix):] == suffix, "missing production endpoint")
    report = (RECORD_FRONT if route == RECORD else SCALAR_FRONT if route == SCALAR else FAMILY_FRONT if route == FAMILY else FRONT) + REPORT_FRONT
    source = route or HERE / "front"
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


def readiness(work: Path, data: bytes) -> bytes:
    packet = work / "rust-run.json"
    packet.write_bytes(data)
    first = "RustSearchReadiness"
    (work / (first + ".lean")).write_bytes((HERE / (first + ".lean")).read_bytes())
    check(work, first)
    imports(work, "loaded.json")
    require(packet.read_bytes() == data, "input changed during readiness")
    return (work / "proposal.json").read_bytes()


def prove(work: Path, data: bytes, proposed: bytes) -> dict:
    route = proof_plan(json.loads(data))
    # Proof regression also runs on withheld captures. Only main issues a claim.
    print("executable premises passed, kernel check pending", file=sys.stderr)
    proof(work, "RustSearchKernel", ROWS, "rows", data, proposed)
    print("row theorem checked, production proof pending", file=sys.stderr)
    production(work, data, proposed, route)
    print("translation and alignment proved, final packet check pending", file=sys.stderr)
    return json.loads(proof(work, "RustSearchVerify", AFTER, "verified", data, proposed, route))


def verify(work: Path, data: bytes) -> dict:
    proposed = readiness(work, data)
    require((work / "order").read_bytes() == b"eligible",
            "unsupported: nested action continuation (#608)")
    return prove(work, data, proposed)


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
        result = verify(work, data)
        if result["result"]["kind"] == "deadlock":
            route = DEADLOCK_CONTRACT
        require((work / "route").read_text() == RECORDING_CONTRACT, "recording contract changed")
        return dict(contract=route, **result)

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
    if sys.argv[1:] == ["--preflight"] and SOURCE.is_dir():
        leaf = "B0V1Preflight"
        shutil.copyfile(SOURCE / (leaf + ".lean"), leaf + ".lean")
        check(Path.cwd(), leaf)
        print(Path("provider").read_text())
        return
    require(len(sys.argv) == 1, "invalid checker arguments")
    packet = Path("rust-run.json")
    claim = Path("claim.json")
    require(packet.is_file() and not packet.is_symlink() and not claim.exists(), "invalid stage")
    data = packet.read_bytes()
    with TemporaryDirectory(dir=packet.parent.resolve()) as folder:
        result = (versioned if SOURCE.is_dir() else verify)(Path(folder), data)
    require(packet.read_bytes() == data, "parent input changed")
    version = 3 if SOURCE.is_dir() else 2 if result["result"]["kind"] == "deadlock" else 1
    reply = dict(schema=f"vrai.rust-search-claim/{version}", input=sha256(data).hexdigest(), **result)
    encoded = json.dumps(reply, separators=(",", ":")).encode()
    with claim.open("xb") as f:
        f.write(encoded)
    if SOURCE.is_dir():
        print("contract", result["contract"], file=sys.stderr)
    print("claim-sha256", sha256(encoded).hexdigest(), file=sys.stderr)
    print("certified")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError) as error:
        sys.exit(str(error))
