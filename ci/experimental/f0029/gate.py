"""Compile the experimental #585 foundation from a single source checkout."""
from __future__ import annotations

from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
EXPERIMENTAL = ROOT / "formal/experimental"
FRONT = EXPERIMENTAL / "f0029"
TOOLCHAIN = ROOT / "formal/Pipeline/lean-toolchain"
MODELS = ("one_proc", "two_procs")
CONTROLS = ("RustSearchImportAudit", "RustSearchControls")
ENDPOINTS = ("RustSearchProofAudit", "RustSearchReceiptControls", "RustSearchStatements")
FIXTURES = ("SemQuote", "SemFixtures", "SemVerdictControls", "ScopeReceiptJoint",
            "SemOutcomeLostUpdate")
FIXTURE_FRONT = ("InstanceInput", "InstanceDispatch", "InstanceRecord", "InstanceMembers",
                 "RustSearchFront", "RustSearchPlain", "InstanceRustInit", "RustSearchActions",
                 "RustSearchDispatch", "RustSearchPredicates", "InstanceRustBodies",
                 "InstanceRustSettings", "InstanceRustGraph")
FIXTURE_END = ("RustSearchFixtureOne", "RustSearchFixtureTwo")


def require(ok: bool, error: str) -> None:
    if not ok:
        raise ValueError(error)


def pinned(manifest: str = "sources.sha256") -> set[Path]:
    files: set[Path] = set()
    for line in (HERE / manifest).read_text().splitlines():
        digest, name = line.split("  ")
        path = ROOT / name
        require(path.resolve() == path and path.is_relative_to(ROOT) and path not in files,
                f"invalid source pin: {name}")
        require(sha256(path.read_bytes()).hexdigest() == digest, f"source differs: {name}")
        files.add(path)
    return files


def stage(out: Path) -> tuple[list[str], list[str]]:
    """Resolve even transitive project imports here. Never consult Git or installed oleans."""
    pins = pinned()
    generic = out / "generic"
    generic.mkdir()
    firewall = EXPERIMENTAL / "semantics/firewall.py"
    used = {TOOLCHAIN, firewall, FRONT / "rust_imports.py", FRONT / "rust_fixture.py",
            FRONT / "rust-search.modules", FRONT / "rust-proof.modules",
            ROOT / "spock/specs/lost_update.spock"}
    for path in pins:
        if path.parent in (EXPERIMENTAL / "scope", EXPERIMENTAL / "semantics"):
            shutil.copyfile(path, generic / path.name)
    for args in ("--self-test", "SemObservation SemValue SemFrame SemEval SemSystem SemCheck SemVerdict",
                 "--generic SemVerdict SemEngine SemDomain SemOutcome", "--consumer SemCorrupt",
                 "--domain SemOutcomeLostUpdate"):
        subprocess.run([sys.executable, "-IB", "firewall.py", *args.split()], cwd=generic, check=True)
    audit = runpy.run_path(str(FRONT / "rust_imports.py"))
    audit["main"](generic)
    parser = runpy.run_path(str(firewall))
    parser["COMMANDS"].add("run_cmd")
    paths: dict[str, Path] = {}
    edges: dict[str, list[str]] = {}

    def visit(name: str) -> None:
        if name in edges:
            return
        origin = EXPERIMENTAL / ("scope" if name.startswith("Scope") else "semantics")
        path = audit["source"]("InstanceProgram" if name == "InstanceDerivation" else name, origin)
        require(path in pins, f"unreviewed source for {name}: {path}")
        used.add(path)
        paths[name] = path
        edges[name] = sorted(audit["project"](parser["imports"](path.read_text())))
        for dep in edges[name]:
            visit(dep)

    visit("RustSearchVerify")
    core = (FRONT / "rust-search.modules").read_text().split()
    extra = (FRONT / "rust-proof.modules").read_text().split()
    require(len(core + extra) == len(set(core + extra)) == 321, "unexpected verifier inventory")
    audit["check"]({"RustSearchVerify"}, edges, set(core + extra))
    print(f"source firewall: {len(edges)} verifier modules without probes", flush=True)
    for name in (*CONTROLS, *ENDPOINTS, "InstanceRustSwap", *FIXTURE_END):
        visit(name)

    # Only descendants of the two input quotations depend on the packet.
    shared: list[str] = []
    local: list[str] = []
    for name in TopologicalSorter(edges).static_order():
        if name in (*CONTROLS, *ENDPOINTS, "InstanceRustSwap", *FIXTURES, *FIXTURE_END):
            continue
        if name in ("RustSearchKernel", "InstanceInput") or any(dep in local for dep in edges[name]):
            local.append(name)
        else:
            shared.append(name)
    require(len(shared) == 321 and len(local) == 22, "unexpected build partition")

    def copy(name: str, dest: Path) -> None:
        target = dest / (name.replace(".", "/") + ".lean")
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(paths[name], target)

    shutil.copyfile(TOOLCHAIN, out / "lean-toolchain")
    for name in shared:
        copy(name, out / "src")
    for name in CONTROLS:
        copy(name, out)
    fixture = out / "fixture"
    for name in FIXTURES:
        copy(name, fixture)
    runpy.run_path(str(FRONT / "rust_fixture.py"))["stage"](fixture)
    for role, endpoint in zip(MODELS, FIXTURE_END):
        folder = out / role
        folder.mkdir()
        capture = HERE / "captures" / (role + ".json")
        used.add(capture)
        shutil.copyfile(capture, folder / "rust-run.json")
        packet = json.loads((folder / "rust-run.json").read_bytes())
        require(packet["requested"]["model"] == role, f"mislabelled capture: {role}")
        (folder / "selection").write_text(role)
        (folder / "surface.json").write_text(
            json.dumps(packet["graph"], ensure_ascii=False, separators=(",", ":")))
        for name in (*local, *ENDPOINTS):
            copy(name, folder)
        for name in (*FIXTURE_FRONT, endpoint):
            if not (fixture / role / (name + ".lean")).exists():
                copy(name, fixture / role)
    copy("InstanceRustSwap", out / "cross")
    copy("RustSearchVerify", out / "recross")
    shutil.copyfile(out / "two_procs/rust-run.json", out / "recross/rust-run.json")
    require(used == pins, f"pin inventory differs: {sorted(used ^ pins)}")
    print(f"reviewed inputs: {len(pins)}, shared: {len(shared)}, per packet: {len(local)}", flush=True)
    return shared, local


def check_statements(report: Path) -> None:
    policy = json.loads((HERE / "statements.json").read_text())
    rows = json.loads(report.read_text())
    actual = dict(rows)
    expected = policy["endpoints"]
    require(len(rows) == len(actual) == 8 and actual.keys() == expected.keys(),
            f"missing, duplicate or unexpected endpoint: {report}")
    for name, additional in expected.items():
        allowed = sorted(policy["common"] + additional)
        got = actual[name]
        require(got == allowed, f"statement dependencies differ for {name}: "
                f"added {sorted(set(got) - set(allowed))}, removed {sorted(set(allowed) - set(got))}")
    print(f"statement audit: {len(actual)} endpoints", flush=True)


def check_result(name: str, code: int, log: str, reject: bool) -> None:
    if reject:
        require(code == 1 and "(kernel) let-declaration type mismatch 'same'" in log and
                "unapproved dependency in Rust search verification" in log,
                f"missing rejection of crossed packet: {log}")
        print("rejected a different packet against the first derivation", flush=True)
        return
    require(code == 0 and "sorryAx" not in log and "declaration uses 'sorry'" not in log,
            f"{name} failed ({code}): {log}")
    if name == "RustSearchControls":
        for marker in (*(f"checked {role} and corruption controls" for role in MODELS),
                       "rejected 39 source receipt mutations"):
            require(marker in log, f"missing control: {marker}")
    if name in (*ENDPOINTS, *FIXTURE_END, "RustSearchVerify", "InstanceRustSwap"):
        require("depends on axioms:" in log or "does not depend on any axioms" in log,
                f"missing axiom report: {name}")


def compile_one(cwd: Path, name: str, search: list[Path], *, reject: bool = False) -> None:
    leaf = name.replace(".", "/")
    shared = cwd.name == "src"
    dest = (search[0] if shared else cwd) / (leaf + ".olean")
    dest.parent.mkdir(parents=True, exist_ok=True)
    args = ["lean", "-j1", "-M16384"]
    if not shared:
        args.append("-DwarningAsError=true")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, search)),
               ELAN_TOOLCHAIN=TOOLCHAIN.read_text().strip())
    result = subprocess.run([*args, "-o", str(dest), leaf + ".lean"], cwd=cwd, env=env,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    check_result(name, result.returncode, result.stdout, reject)
    if not reject and result.stdout:
        print(result.stdout, end="", flush=True)


def verify(out: Path, shared: list[str], local: list[str]) -> None:
    modules = out / "modules"
    for name in shared:
        compile_one(out / "src", name, [modules])
    for name in CONTROLS:
        compile_one(out, name, [modules])
    audit = runpy.run_path(str(FRONT / "rust_imports.py"))
    for role in MODELS:
        folder = out / role
        print(f"verifying {role}", flush=True)
        for name in (*local, *ENDPOINTS):
            compile_one(folder, name, [folder, modules])
        audit["main"](out / "generic", out / "rust-imports.json", FRONT, folder / "proof-imports.json")
        check_statements(folder / "statements.json")
    cross = out / "cross"
    shutil.copyfile(out / "two_procs/InstanceInput.olean", cross / "InstanceInput.olean")
    compile_one(cross, "InstanceRustSwap", [cross, out / "one_proc", modules])
    compile_one(out / "recross", "RustSearchVerify", [out / "one_proc", modules], reject=True)
    fixture = out / "fixture"
    for name in FIXTURES:
        compile_one(fixture, name, [fixture, modules])
    for role, endpoint in zip(MODELS, FIXTURE_END):
        for name in (*FIXTURE_FRONT, endpoint):
            compile_one(fixture / role, name, [fixture / role, fixture, modules])


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--sources"]):
        sys.exit("usage: gate.py [--sources]")
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        shared, local = stage(root)
        if not sys.argv[1:]:
            verify(root, shared, local)
