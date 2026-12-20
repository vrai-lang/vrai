"""Stage only the reviewed #585 generic Lean closure. No build or search here."""
from __future__ import annotations

from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shlex
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

CONSUMER = "b577d6d5307708d9165f5bb936b211aa97da9e92"
SOURCE = "410e3dfee0046c8acf743ef3fde315e20a55596e"
ROOT = Path(__file__).resolve().parents[3]
VERSION = "leanprover--lean4---v4.37.0"
PIN = "b9738feb65adb37c0c7d12c61ce445e77e8a4cb8cfc4301fee9dd9481fee6f81"
TARGETS = ("RustSearchKernel.lean", "RustSearchVerify.lean")
CHECKER = (*TARGETS, "RustSearchReadiness.lean", "rust_search_check.py", "edges.json")


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def digest(path: Path) -> str:
    require(path.is_file() and not path.is_symlink(), f"missing or indirect file {path}")
    return sha256(path.read_bytes()).hexdigest()


def reviewed(out: Path) -> None:
    inputs = [out / name for name in CHECKER]
    inputs.extend(p for p in (out / "src").rglob("*") if p.is_file())
    files = {str(p.relative_to(out)): digest(p) for p in inputs}
    actual = sha256(json.dumps(files, sort_keys=True).encode()).hexdigest()
    require(actual == PIN, f"reviewed consumer sources differ: {actual}")


def archive(rev: str, dest: Path, *paths: str) -> None:
    data = subprocess.check_output(["git", "archive", "--format=tar", rev, *paths], cwd=ROOT)
    subprocess.run(["tar", "-xf", "-", "-C", dest], input=data, check=True)


def sources(tmp: Path, out: Path) -> dict[str, list[str]]:
    archive(CONSUMER, tmp, "formal")
    archive(SOURCE, tmp, "formal/experimental/scope", "formal/experimental/semantics")
    formal = tmp / "formal"
    here = formal / "experimental/f0029"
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
    require(len(set(modules)) == len(modules) == 239, "unexpected module inventory")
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
    reviewed(out)
    return edges


def stage(delivery: Path, out: Path) -> None:
    runner = delivery / "lane_lean.py"
    lean = Path.home() / ".elan/toolchains" / VERSION / "bin/lean"
    require(delivery.is_absolute() and delivery.name == "delivery-v2" and runner.is_file()
            and lean.is_file(), "expected delivery-v2 and the stock toolchain")
    require(out.is_relative_to("/private/tmp") and out.resolve() == out and ":" not in str(out),
            "expected a fresh canonical /private/tmp directory")
    out.mkdir(mode=0o700)
    with TemporaryDirectory() as tmp:
        edges = sources(Path(tmp), out)
    modules = out / "modules"
    modules.mkdir()
    lines = ["#!/usr/bin/env bash", "set -euo pipefail", "cd " + shlex.quote(str(out / "src"))]
    for name in TopologicalSorter(edges).static_order():
        stem = name.replace(".", "/")
        obj = modules / (stem + ".olean")
        obj.parent.mkdir(exist_ok=True, parents=True)
        lines.append(shlex.join(["python3", "-B", str(runner), "--lean-path", str(modules),
                                 str(lean), "-j1", "-M16384", "-o", str(obj), stem + ".lean"]))
    (out / "guarded.sh").write_text("\n".join(lines) + "\n")
    print(f"staged {len(edges)} reviewed inputs at {out}")


def seal(delivery: Path, work: Path, out: Path) -> None:
    """Trust this fresh guarded build, then freeze its outputs into the CLI build."""
    reviewed(work)
    require(out.is_relative_to("/private/tmp") and out.resolve() == out and ":" not in str(out),
            "expected a fresh canonical /private/tmp directory")
    out.mkdir(mode=0o700)
    for name in CHECKER:
        shutil.copyfile(work / name, out / name)
    for module in json.loads((out / "edges.json").read_text()):
        obj = Path("modules") / (module.replace(".", "/") + ".olean")
        require(not (work / obj).is_symlink(), "indirect module")
        (out / obj).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(work / obj, out / obj)
    runner = delivery / "lane_lean.py"
    lean = Path.home() / ".elan/toolchains" / VERSION / "bin/lean"
    require(delivery.is_absolute() and delivery.name == "delivery-v2", "expected lane guard")
    (out / "tools").write_text(f"{runner}\n{lean}\n")
    hashes = {str(p.relative_to(out)): digest(p) for p in out.rglob("*") if p.is_file()}
    python = Path(sys.executable).resolve()
    for p in [runner, delivery / "lean_guard.py", lean, python]:
        hashes[str(p)] = digest(p)
    manifest = out / "manifest.json"
    manifest.write_text(json.dumps(dict(python=str(python), hashes=hashes), sort_keys=True))
    print(digest(manifest))


if __name__ == "__main__":
    if sys.argv[1] == "seal":
        seal(*map(Path, sys.argv[2:]))
    else:
        stage(*map(Path, sys.argv[1:]))
