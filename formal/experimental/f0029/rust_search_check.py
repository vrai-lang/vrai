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

HERE = Path(__file__).resolve().parent
FAMILY = HERE / "front/family"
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


def family_plan(model: str, proposed: bytes) -> bool:
    # A selector chooses a proof attempt only. Both routes must still prove
    # the full packet, including graph, model, requests and executed IR.
    require(model == json.loads(proposed)["model"], "model selection mismatch")
    return model == "three_rms"


def plan_for(family: bool) -> dict:
    return json.loads((FAMILY / "plan.json" if family else HERE / "front.json").read_bytes())


def imports(work: Path, filename: str, family: bool = False) -> None:
    expected = json.loads((HERE / "edges.json").read_bytes())
    if filename != "loaded.json":
        expected["RustSearchReadiness"] = ["RustSearchQuote"]
    if filename == "rows-imports.json":
        expected["RustSearchChunks"] = ["RustSearch"]
    if filename in ("front-imports.json", "verified-imports.json"):
        plan = plan_for(family)
        expected.update(plan["shared"])
        expected.update(plan["local"])
        # The main file is absent from its own import graph. The installed
        # kernel wrapper also imports the projection and import audit helpers.
        if filename == "front-imports.json":
            leaves = (("RustFamilyEstablished",) if family else
                      ("InstanceRustReaders", "InstanceRustInputs", "InstanceRustParts",
                       "InstanceRustProduction", "InstanceRustInventory"))
            for leaf in leaves:
                del expected[leaf]
        expected["RustSearchKernel"] = ["RustSearchChunks", "RustSearchQuote", "RustSearchReadiness"]
    def project(name: str) -> bool:
        return name.split(".")[0] not in {"Init", "Std", "Lean"}
    path = work / filename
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


def conclusion(work: Path, output: str, data: bytes, proposed: bytes, family: bool = False) -> bytes:
    imports(work, output + "-imports.json", family)
    require((work / "rust-run.json").read_bytes() == data, f"input changed during {output}")
    result = (work / (output + ".json")).read_bytes()
    require(result == proposed, f"{output} and proposed result disagree")
    return result


def proof(work: Path, leaf: str, after: str, output: str, data: bytes, proposed: bytes,
          family: bool = False) -> bytes:
    template = ((FAMILY if family else HERE) / (leaf + ".lean")).read_text()
    (work / (leaf + ".lean")).write_text("import RustSearchReadiness\n" + template + after)
    check(work, leaf)
    return conclusion(work, output, data, proposed, family)


def stage_family(work: Path, names: list[str]) -> set[str]:
    """Copy only sealed graph lemmas. A healthy key miss leaves LEAN_PATH unchanged."""
    # Checker::load authenticates the whole manifest against the CLI before
    # and after verification. Check the bytes we actually stage against it.
    hashes = json.loads((HERE / "manifest.json").read_bytes())["hashes"]
    sealed = {k for k in hashes if k.startswith("bundle/")}
    root = HERE / "bundle"
    if not sealed:
        require(not root.exists() and not root.is_symlink(), "unsealed family bundle")
        return set()
    objects = {name: f"modules/{name}.olean" for name in names}
    leaves = {"surface.json", "selection", "imports.json", "exporter.sha256", *objects.values()}
    require(len(objects) == len(names) == 32 and sealed == {"bundle/" + k for k in leaves},
            "incomplete family bundle")
    content = {}
    for leaf in leaves:
        path = root / leaf
        require(path.is_file() and not path.is_symlink(), f"missing family input {leaf}")
        data = path.read_bytes()
        require(sha256(data).hexdigest() == hashes["bundle/" + leaf],
                f"changed family input {leaf}")
        content[leaf] = data
    exporter = sha256((HERE.parent / "surface_ast_dump").read_bytes()).hexdigest()
    require(content["exporter.sha256"] == (exporter + "\n").encode(), "changed family exporter")
    if any(content[k] != (work / k).read_bytes() for k in ("surface.json", "selection")):
        return set()
    for name, leaf in objects.items():
        with (work / (name + ".olean")).open("xb") as output:
            output.write(content[leaf])
    return set(names)


def production(work: Path, data: bytes, proposed: bytes) -> bool:
    # InstanceInput or InductionSelect reads this projection. Kernel.sameInput
    # or Kernel.Anchor.selected proves equality with the packet's own pair.
    packet = json.loads(data)
    family = family_plan(packet["requested"]["model"], proposed)
    graph = json.dumps(packet["graph"], sort_keys=True, ensure_ascii=False, separators=(",", ":"))
    (work / "surface.json").write_bytes(graph.encode())
    (work / "selection").write_text(packet["requested"]["model"], encoding="utf-8")
    plan = plan_for(family)
    local = plan["local"]
    reused = stage_family(work, plan["bundle"]) if family else set()
    suffix = (["RustFamilyEstablished"] if family else
              ["InstanceRustReaders", "InstanceRustInputs", "InstanceRustParts",
               "InstanceRustProduction", "InstanceRustInventory"])
    require(list(local)[-len(suffix):] == suffix, "missing production endpoint")
    report = (FAMILY_FRONT if family else FRONT) + REPORT_FRONT
    source = FAMILY if family else HERE / "front"
    for leaf in local:
        if leaf == "RustSearchKernel" or leaf in reused:
            continue  # Freshly checked rows or exact-match graph lemmas.
        path = leaf + ".lean"
        src = (source / path).read_text()
        (work / path).write_text(src + (report if leaf == suffix[0] else ""))
        check(work, leaf)
        if leaf == suffix[0]:
            conclusion(work, "front", data, proposed, family)
            print("both production checker passes proved", file=sys.stderr)
    return family


def verify(work: Path, data: bytes) -> dict:
    packet = work / "rust-run.json"
    packet.write_bytes(data)
    first = "RustSearchReadiness"
    (work / (first + ".lean")).write_bytes((HERE / (first + ".lean")).read_bytes())
    check(work, first)
    imports(work, "loaded.json")
    require(packet.read_bytes() == data, "input changed during readiness")
    proposed = (work / "proposal.json").read_bytes()
    print("executable premises passed, kernel check pending", file=sys.stderr)
    proof(work, "RustSearchKernel", ROWS, "rows", data, proposed)
    print("row theorem checked, production proof pending", file=sys.stderr)
    family = production(work, data, proposed)
    print("translation and alignment proved, final packet check pending", file=sys.stderr)
    return json.loads(proof(work, "RustSearchVerify", AFTER, "verified", data, proposed, family))


def main() -> None:
    packet = Path("rust-run.json")
    claim = Path("claim.json")
    require(packet.is_file() and not packet.is_symlink() and not claim.exists(), "invalid stage")
    data = packet.read_bytes()
    with TemporaryDirectory(dir=packet.parent.resolve()) as folder:
        result = verify(Path(folder), data)
    require(packet.read_bytes() == data, "parent input changed")
    reply = dict(schema="vrai.rust-search-claim/1", input=sha256(data).hexdigest(), **result)
    encoded = json.dumps(reply, separators=(",", ":")).encode()
    with claim.open("xb") as f:
        f.write(encoded)
    print("claim-sha256", sha256(encoded).hexdigest(), file=sys.stderr)
    print("certified")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, KeyError, IndexError) as error:
        sys.exit(str(error))
