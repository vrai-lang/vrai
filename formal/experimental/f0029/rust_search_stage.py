"""Build and seal the #585 checker from the integrated checkout."""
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
from time import monotonic

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
PIN = "3a78dca0947a302abbb11c6f762cd87006bf01ee08ef4f5f7de25c188a6dc0c8"
TARGETS = ("RustSearchKernel.lean", "RustSearchVerify.lean")
CHECKER = (*TARGETS, "RustSearchReadiness.lean", "rust_search_check.py", "edges.json", "front.json")


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def digest(path: Path) -> str:
    require(path.is_file() and not path.is_symlink(), f"missing or indirect file {path}")
    return sha256(path.read_bytes()).hexdigest()


def reviewed(out: Path) -> None:
    inputs = [out / name for name in CHECKER]
    for folder in ("src", "front"):
        inputs.extend(p for p in (out / folder).rglob("*") if p.is_file())
    files = {str(p.relative_to(out)): digest(p) for p in inputs}
    actual = sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()
    require(actual == PIN, f"reviewed consumer sources differ: {actual}")


def front_sources(out: Path, core: dict[str, list[str]], audit: dict,
                  parser: dict, generic: Path) -> dict[str, list[str]]:
    """Separate the capture-specific production proof from its shared parents."""
    edges: dict[str, list[str]] = {}
    paths: dict[str, Path] = {}

    def visit(name: str) -> None:
        if name in core or name in edges:
            return
        module = "InstanceProgram" if name == "InstanceDerivation" else name
        src = audit["source"](module, generic)
        paths[name] = src
        edges[name] = sorted(audit["project"](parser["imports"](src.read_text())))
        for dep in edges[name]:
            visit(dep)

    visit("InstanceRustInventory")
    allowed = (HERE / "rust-proof.modules").read_text().split()
    proof = {**core, **edges, "RustSearchVerify": ["InstanceRustInventory"]}
    require(set(allowed) == {*edges, "RustSearchVerify"}, "unexpected proof permissions")
    audit["check"]({"RustSearchVerify"}, proof, set(core) | set(allowed))
    shared: dict[str, list[str]] = {}
    local: dict[str, list[str]] = {}
    (out / "front").mkdir()
    for name in TopologicalSorter(edges).static_order():
        if name in core:
            continue
        deps = edges[name]
        if name in ("RustSearchKernel", "InstanceInput") or any(dep in local for dep in deps):
            local[name] = deps
            if name == "RustSearchKernel":
                continue
            dest = out / "front" / (name + ".lean")
        else:
            shared[name] = deps
            dest = out / "src" / (name.replace(".", "/") + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(paths[name], dest)
    require((len(shared), len(local)) == (59, 21), "unexpected production proof inventory")
    # Preserve dependency order for the per-capture compiler.
    (out / "front.json").write_text(json.dumps(dict(shared=shared, local=local)))
    return shared


def family_sources(out: Path, core: dict[str, list[str]], shared: dict[str, list[str]],
                   audit: dict, parser: dict) -> dict[str, list[str]]:
    """Stage the fixed-size transaction proof, excluding the retained-packet test leaf."""
    anchor = runpy.run_path(str(FORMAL.parent / "ci/experimental/f0029/anchor.py"))
    paths, graph = anchor["proof_plan"](out, core.keys() | shared.keys(), audit, parser)
    require(core.keys() <= graph.keys() and len(graph) == 364, "unexpected family closure")
    front = out / "front/family"
    front.mkdir()
    parents = {k: v for k, v in shared.items() if k in graph}
    local: dict[str, list[str]] = {}
    static: dict[str, list[str]] = {}
    for name, deps in graph.items():
        if name not in paths:
            continue
        if name in ("InductionSelect", "RustSearchKernel") or deps & local.keys():
            local[name] = sorted(deps)
            if name == "RustSearchKernel":
                continue
            dest = front
        else:
            static[name] = sorted(deps)
            dest = out / "src"
        shutil.copyfile(paths[name], dest / (name + ".lean"))
    require((len(parents), len(static), len(local)) == (54, 26, 40),
            "unexpected family proof inventory")
    (front / "plan.json").write_text(json.dumps(dict(shared={**parents, **static}, local=local)))
    # Only the provider of Kernel.established changes. Pin both complete sources.
    first, body = (out / "RustSearchVerify.lean").read_text().split("\n", 1)
    require(first == "import InstanceRustInventory", "unexpected verification entry point")
    (front / "RustSearchVerify.lean").write_text("import RustFamilyEstablished\n" + body)
    return static


def b0_sources(out: Path, core: dict[str, list[str]], shared: dict[str, list[str]],
               audit: dict, parser: dict) -> dict[str, list[str]]:
    """Only the transitive proof of the B0 endpoint. No fixtures or controls."""
    front = out / "front/b0"
    front.mkdir()
    allowed = set((HERE / "rust-b0.modules").read_text().split())
    edges = {}
    for name in sorted(allowed):
        if name in shared:
            edges[name] = shared[name]
        else:
            src = (HERE / (name + ".lean")).read_text()
            edges[name] = sorted(audit["project"](parser["imports"](src)))
    audit["check"]({"RustB0Established"}, {**core, **edges}, core.keys() | allowed)
    parents = {}
    local = {}
    added = {}
    for name in TopologicalSorter(edges).static_order():
        if name in core:
            continue
        deps = edges[name]
        if name in shared:
            parents[name] = deps
            continue
        if name == "RustSearchKernel" or local.keys() & set(deps):
            local[name] = deps
            if name == "RustSearchKernel":
                continue
            dest = front
        else:
            require(name.startswith("B0"), "unexpected shared B0 module")
            added[name] = deps
            dest = out / "src"
        shutil.copyfile(HERE / (name + ".lean"), dest / (name + ".lean"))
    require((len(parents), len(added), len(local)) == (48, 57, 6), "unexpected B0 proof inventory")
    (front / "plan.json").write_text(json.dumps(dict(shared={**parents, **added}, local=local)))
    first, body = (out / "RustSearchVerify.lean").read_text().split("\n", 1)
    require(first == "import InstanceRustInventory", "unexpected verification entry point")
    (front / "RustSearchVerify.lean").write_text("import RustB0Established\n" + body)
    return added


def sources(tmp: Path, out: Path) -> dict[str, list[str]]:
    formal = FORMAL
    here = HERE
    generic = tmp / "generic"
    generic.mkdir()
    for name in ("scope", "semantics"):
        for path in (formal / "experimental" / name).glob("*.lean"):
            shutil.copyfile(path, generic / path.name)
    shutil.copyfile(formal / "experimental/semantics/firewall.py", generic / "firewall.py")
    for args in (["--self-test"], "SemObservation SemValue SemFrame SemEval SemSystem SemCheck SemVerdict".split(),
                 "--generic SemVerdict SemEngine SemDomain SemOutcome".split(),
                 ["--consumer", "SemCorrupt"]):
        subprocess.run([sys.executable, "-IB", "firewall.py", *args], cwd=generic, check=True)
    audit = runpy.run_path(str(here / "rust_imports.py"))
    audit["main"](generic)
    parser = runpy.run_path(str(generic / "firewall.py"))
    parser["COMMANDS"].add("run_cmd")
    modules = (here / "rust-search.modules").read_text().split()
    require(len(set(modules)) == len(modules) == 244, "unexpected module inventory")
    edges = {}
    for name in modules:
        src = audit["source"](name, generic)
        edges[name] = sorted(audit["project"](parser["imports"](src.read_text())))
        dst = out / "src" / (name.replace(".", "/") + ".lean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
    for name in TARGETS:
        shutil.copyfile(here / name, out / name)
    for name in ("RustSearchReadiness.lean", "rust_search_check.py"):
        shutil.copyfile(Path(__file__).with_name(name), out / name)
    (out / "edges.json").write_text(json.dumps(edges, sort_keys=True, separators=(",", ":")))
    shared = front_sources(out, edges, audit, parser, generic)
    static = family_sources(out, edges, shared, audit, parser)
    b0 = b0_sources(out, edges, {**shared, **static}, audit, parser)
    reviewed(out)
    return {**edges, **shared, **static, **b0}


def toolchain() -> Path:
    version = (FORMAL / "TypedTLA/lean-toolchain").read_text().strip()
    lean = Path(subprocess.check_output(["elan", "which", "lean"], text=True,
                                       env=dict(os.environ, ELAN_TOOLCHAIN=version)).strip())
    require(lean.is_absolute() and lean.is_file(), f"install {version} with elan")
    return lean.resolve(strict=True)


def compile_base(work: Path, lean: Path, edges: dict[str, list[str]],
                 guard: Path | None = None) -> None:
    modules = work / "modules"
    modules.mkdir()
    start = monotonic()
    for name in TopologicalSorter(edges).static_order():
        stem = name.replace(".", "/")
        obj = modules / (stem + ".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        cmd = [lean, "-j1", "-M16384", "-o", obj, stem + ".lean"]
        if guard is None:
            subprocess.run(cmd, cwd=work / "src", env={"LEAN_PATH": str(modules)}, check=True)
        else:
            # Resource accounting at build time. The installation itself has
            # exactly the usual toolchain, manifest and checker.
            subprocess.run([sys.executable, "-B", guard, "--lean-path", modules, *cmd],
                           cwd=work / "src", check=True)
            require(0 < obj.stat().st_size < 64 * 1024**2, f"object size for {name}")
    print(f"rebuilt {len(edges)} shared modules in {monotonic() - start:.3f}s", file=sys.stderr)


def install(out: Path, *, guard: Path | None = None) -> None:
    # One build from an empty directory. No precompiled objects, cache or
    # caller-supplied build plan can enter this installation.
    require(out.is_absolute() and ":" not in str(out), "expected absolute installation directory")
    out.mkdir(mode=0o700)
    lean = toolchain()
    compiler = digest(lean)
    with TemporaryDirectory(dir=out) as folder:
        work = Path(folder)
        edges = sources(work, work)
        compile_base(work, lean, edges, guard)
        reviewed(work)
        require(digest(lean) == compiler, "compiler changed during installation")
        checker = out / "checker"
        checker.mkdir()
        for name in CHECKER:
            shutil.copyfile(work / name, checker / name)
        shutil.copytree(work / "front", checker / "front")
        for module in edges:
            obj = Path("modules") / (module.replace(".", "/") + ".olean")
            require((work / obj).is_file() and not (work / obj).is_symlink(), "bad object")
            (checker / obj).parent.mkdir(exist_ok=True, parents=True)
            shutil.copyfile(work / obj, checker / obj)
    (checker / "tools").write_text(str(lean) + "\n")
    (checker / "sources.sha256").write_text(PIN + "\n")
    hashes = {str(p.relative_to(checker)): digest(p) for p in checker.rglob("*") if p.is_file()}
    python = Path(sys.executable).resolve()
    hashes.update({str(lean): compiler, str(python): digest(python)})
    manifest = checker / "manifest.json"
    manifest.write_text(json.dumps(dict(python=str(python), hashes=hashes), sort_keys=True))
    (out / "seal").write_text(digest(manifest) + "\n")


if __name__ == "__main__":
    install(Path(sys.argv[1]).resolve())
