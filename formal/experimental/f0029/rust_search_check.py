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


def imports(work: Path, filename: str) -> None:
    expected = json.loads((HERE / "edges.json").read_bytes())
    if filename != "loaded.json":
        expected["RustSearchReadiness"] = ["RustSearchQuote"]
    if filename in ("front-imports.json", "verified-imports.json"):
        plan = json.loads((HERE / "front.json").read_bytes())
        expected.update(plan["shared"])
        expected.update(plan["local"])
        # The main file is absent from its own import graph. The installed
        # kernel wrapper also imports the projection and import audit helpers.
        if filename == "front-imports.json":
            for leaf in ("InstanceRustReaders", "InstanceRustInputs", "InstanceRustParts",
                         "InstanceRustProduction", "InstanceRustInventory"):
                del expected[leaf]
        expected["RustSearchKernel"] = ["RustSearchQuote", "RustSearchReadiness"]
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


def conclusion(work: Path, output: str, data: bytes, proposed: bytes) -> bytes:
    imports(work, output + "-imports.json")
    require((work / "rust-run.json").read_bytes() == data, f"input changed during {output}")
    result = (work / (output + ".json")).read_bytes()
    require(result == proposed, f"{output} and proposed result disagree")
    return result


def proof(work: Path, leaf: str, after: str, output: str, data: bytes, proposed: bytes) -> bytes:
    template = (HERE / (leaf + ".lean")).read_text()
    (work / (leaf + ".lean")).write_text("import RustSearchReadiness\n" + template + after)
    check(work, leaf)
    return conclusion(work, output, data, proposed)


def production(work: Path, data: bytes, proposed: bytes) -> None:
    # InstanceInput reads the finite projection. Kernel.sameInput proves
    # equality of the quoted graph and selector with the packet's own pair.
    packet = json.loads(data)
    (work / "surface.json").write_text(json.dumps(packet["graph"], ensure_ascii=False,
                                                 separators=(",", ":")), encoding="utf-8")
    (work / "selection").write_text(packet["requested"]["model"], encoding="utf-8")
    plan = json.loads((HERE / "front.json").read_bytes())["local"]
    require(list(plan)[-5:] == ["InstanceRustReaders", "InstanceRustInputs", "InstanceRustParts",
                                "InstanceRustProduction", "InstanceRustInventory"],
            "missing production endpoint")
    for leaf in plan:
        if leaf == "RustSearchKernel":
            continue  # The already checked, capture-specific row theorem.
        path = leaf + ".lean"
        src = (HERE / "front" / path).read_text()
        (work / path).write_text(src + (FRONT if leaf == "InstanceRustReaders" else ""))
        check(work, leaf)
        if leaf == "InstanceRustReaders":
            conclusion(work, "front", data, proposed)
            print("both production checker passes proved, translation pending", file=sys.stderr)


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
    # Proof regression also runs on withheld captures. Only main issues a claim.
    print("executable premises passed, kernel check pending", file=sys.stderr)
    proof(work, "RustSearchKernel", ROWS, "rows", data, proposed)
    print("row theorem checked, production proof pending", file=sys.stderr)
    production(work, data, proposed)
    print("translation and alignment proved, final packet check pending", file=sys.stderr)
    return json.loads(proof(work, "RustSearchVerify", AFTER, "verified", data, proposed))


def verify(work: Path, data: bytes) -> dict:
    proposed = readiness(work, data)
    require((work / "order").read_bytes() == b"eligible",
            "unsupported: nested action continuation (#608)")
    return prove(work, data, proposed)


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
