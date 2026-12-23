"""Private structural replay. No driver calls, dispatch changes or issuance."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
from time import monotonic

HERE = Path(__file__).resolve().parent
FRONT = HERE.parents[1] / "f0029"
SOURCE = HERE.parents[3] / "spock/specs/tcommit.spock"


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def stage_modules(checker: Path, out: Path, lean: Path, seal: str) -> None:
    manifest = checker / "manifest.json"
    require(digest(manifest) == seal, "seal")
    hashes = json.loads(manifest.read_bytes())["hashes"]
    require(hashes[str(lean)] == digest(lean), "wrong compiler")
    for name, expected in hashes.items():
        if not name.startswith("modules/"):
            continue
        require(".." not in Path(name).parts and name.endswith(".olean"), "object path")
        if name.startswith(("modules/Pipeline/Surface/Tr/", "modules/Pipeline/Surface/Tr.",
                            "modules/Pipeline/Surface/Verify/", "modules/Pipeline/Surface/Verify.")):
            continue
        dest = out / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(checker / name, dest)
        require(digest(dest) == expected, name)


def stage(cold: Path, out: Path, lean: Path, packet_hash: str) -> Path:
    require(digest(SOURCE) == "24f339d4ea4cc69cc73d68e69d51a799c8ef520e22af381c583bfae10e08f831",
            "source changed")
    checker = cold / "install/checker"
    report = json.loads((cold / "three_rms.json").read_bytes())
    stage_modules(checker, out, lean, report["evidence"]["identity"]["tools"]["checker"])

    packet = out / "rust-run.json"
    shutil.copyfile(cold / "audit-three_rms/rust-run.json", packet)
    raw = json.loads(packet.read_bytes())
    require(digest(packet) == packet_hash == report["order"]["packet_sha256"] ==
            report["claim"]["input"] == report["evidence"]["certification"]["receipt"], "packet")
    require(raw["requested"] == raw["observed"] and raw["requested"]["run"] == report["invocation"]
            and raw["requested"]["model"] == "three_rms"
            and raw["requested"]["graph"] == "49bdc2f8876f9ad784aefeae79dec51afaf32e825cf4b2f372488c120ec14bff",
            "source identity")
    shutil.copyfile(cold / "quantified/rows.json", out / "rows.json")
    _, program, rows = json.loads((out / "rows.json").read_bytes())
    require(program == raw["program"] and raw["cover"] == [r[0] for r in rows]
            and len(rows) == 34 and sum(len(r[1]) for r in rows) == 93, "capture mismatch")
    cross = out / "cross"
    cross.mkdir()
    shutil.copyfile(cold / "audit-mc/rust-run.json", cross / packet.name)
    other = json.loads((cold / "mc.json").read_bytes())
    require(other["claim"]["model"] == "mc" and digest(cross / packet.name) ==
            other["evidence"]["certification"]["receipt"] != packet_hash, "crossed input")
    print("packet", packet_hash, "34 states, 93 emissions, rows", digest(out / "rows.json"))
    return cross


def sources(out: Path, provider: str = "MapKernel") -> None:
    # Reuse the generic recursion proofs verbatim without importing their
    # later recording-only header machinery. Marker drift fails the build.
    rec = (FRONT / "FamilyRecursion.lean").read_text()
    edges = (FRONT / "RustSearchEdges.lean").read_text()
    core = rec[rec.index("def Safe "):rec.index("/-- Reduce action enumeration")]
    proof = edges[edges.index("abbrev Edge "):edges.index("/-- The proposal")]
    (out / "StructuralRecursion.lean").write_text(
        "import Surface.Check.Model\nnamespace F0029.Family.Decl\nopen Surface Surface.Check\n"
        + core + proof + "end F0029.Family.Decl\n")
    gate = (FRONT / "RustSearchVerify.lean").read_text()
    require(gate.startswith("import InstanceRustInventory\n"), "gate import changed")
    (out / "RustSearchVerify.lean").write_text(
        gate.replace("import InstanceRustInventory", "import " + provider, 1))
    for name in ("Quantified.lean", "QuantifiedRows.lean"):
        shutil.copyfile(HERE.parent / name, out / name)
    for file in HERE.glob("Map*.lean"):
        shutil.copyfile(file, out / file.name)


def replay(cold: Path, out: Path, lean: Path, packet_hash: str) -> None:
    out.mkdir(mode=0o700)
    cross = stage(cold, out, lean, packet_hash)
    sources(out)
    env = dict(LEAN_PATH=f"{out}:{out / 'modules'}", VRAI_QUANTIFIED_ROWS=str(out))
    args = [str(lean), "-j1", "-s65536", "-M12000", "-DwarningAsError=true"]
    for name in ("Quantified", "QuantifiedRows", "MapRows", "MapInput", "StructuralRecursion",
                 "MapPlain", "MapCorrespondence", "MapClosure", "MapEstablished", "MapKernel",
                 "RustSearchVerify", "MapSafe", "MapControls", "MapAudit"):
        start = monotonic()
        result = subprocess.run([*args, "-o", name + ".olean", name + ".lean"], cwd=out,
                                env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / (name + ".log")).write_bytes(result.stdout)
        print(name, f"{monotonic() - start:.2f}s", flush=True)
        if result.returncode or name in ("MapAudit", "RustSearchVerify", "MapControls"):
            print(result.stdout.decode())
        result.check_returncode()
    gate = "RustSearchVerify.lean"
    shutil.copyfile(out / gate, cross / gate)
    bad = subprocess.run([*args, "-o", "RustSearchVerify.olean", gate], cwd=cross, env=env,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (cross / "refusal.log").write_bytes(bad.stdout)
    require(bad.returncode == 1 and b"(kernel) let-declaration type mismatch 'same'" in bad.stdout
            and not (cross / "RustSearchVerify.olean").exists(), "wrong crossed packet failure")
    require(digest(out / "rust-run.json") == packet_hash, "packet drift")
    print("Crossed packet refused at kernel equality")


if __name__ == "__main__":
    replay(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(),
           Path(sys.argv[3]).resolve(), sys.argv[4])
