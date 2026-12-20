"""Installed #585 checker. Its only input is the parent's private rust-run.json."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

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
    runner, lean = (HERE / "tools").read_text().splitlines()
    cmd = [sys.executable, "-B", runner, "--lean-path", f"{work}:{HERE / 'modules'}",
           lean, "-j1", "-M16384", "-DwarningAsError=true"]
    if leaf != "RustSearchVerify":
        cmd.extend(["-o", leaf + ".olean"])
    proc = subprocess.run([*cmd, leaf + ".lean"], cwd=work, capture_output=True)
    audit_process(proc, leaf)


def audit_process(proc: subprocess.CompletedProcess[bytes], leaf: str) -> None:
    if proc.returncode:
        detail = (proc.stdout + proc.stderr)[-3000:].decode(errors="replace")
        raise ValueError(f"{leaf} exit {proc.returncode}: {detail}")
    status = json.loads(proc.stderr.splitlines()[-1])
    require(status["mode"] == "direct" and type(status["exit"]) is int and status["exit"] == 0
            and status["stop_reason"] is None,
            "guard did not complete")
    print(f"{leaf}: {status['wall']:.3f}s, {status['peak_bytes']} bytes", file=sys.stderr)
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
    production(work, data, proposed)
    print("translation and alignment proved, final packet check pending", file=sys.stderr)
    return json.loads(proof(work, "RustSearchVerify", AFTER, "verified", data, proposed))


def main() -> None:
    packet = Path("rust-run.json")
    claim = Path("claim.json")
    require(packet.is_file() and not packet.is_symlink() and not claim.exists(), "invalid stage")
    data = packet.read_bytes()
    with TemporaryDirectory(dir="/private/tmp") as folder:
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
