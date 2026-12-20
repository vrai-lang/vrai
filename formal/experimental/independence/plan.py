"""Emit the experimental SI-05 gate in import order. Never launch a guard from just."""
import argparse
import os
from pathlib import Path
import re
import shlex

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
ROOT = FORMAL.parent
DELIVERY = Path("/Users/vera/github/vrai/.codex-fleet/delivery-v2")
VERSION = (FORMAL / "Pipeline/lean-toolchain").read_text().strip().split(":")[-1]
LEAN = Path.home() / f".elan/toolchains/leanprover--lean4---{VERSION}/bin/lean"


def emit(*args: str | Path) -> None:
    print(shlex.join(map(str, args)))


def plan(out: Path, modules: str | None, start: int, count: int) -> None:
    if not out.is_absolute() or out.exists():
        raise SystemExit("expected a fresh absolute output directory")
    if modules is not None:
        if not modules or os.getenv("GITHUB_ACTIONS") != "true":
            raise SystemExit("hosted mode needs the CI pipeline build")
    elif not out.resolve().is_relative_to("/private/tmp"):
        raise SystemExit("use a fresh directory under /private/tmp")
    lib = out / "lib"
    matrix = out if modules is not None else out / "matrix"
    seen: set[str] = set()
    print("set -euo pipefail")
    emit("cd", ROOT)
    emit("just", "fuzz-test")
    if modules is None:
        emit("mkdir", out)
        target = Path.home() / "Library/Caches/vrai-fleet-cargo-target/debug"
        for crate, kind, name in [("spock-cli", "--bin", "spock"),
                                  ("spock_types", "--example", "ast_dump")]:
            emit("python3", "-B", DELIVERY / "cargo_guard.py", ROOT / "spock", "--",
                 "build", "-p", crate, "--locked", kind, name)
            emit("cp", (target if kind == "--bin" else target / "examples") / name, out / name)
        spock, dump = out / "spock", out / "ast_dump"
    else:
        spock, dump = ROOT / "spock/target/release/spock", ROOT / "spock/target/release/examples/ast_dump"
    emit("just", "experimental-specialization-prepare", matrix, spock, dump, str(start), str(count))
    emit("mkdir", lib)

    def compile_module(base: Path, source: Path, target: Path) -> None:
        flags = ["-DwarningAsError=true"] if base == HERE or base.parent == matrix else []
        args = [LEAN, "-j1", "-M16384", *flags, "-R", base, "-o", target, source]
        if modules is None:
            emit("python3", "-B", DELIVERY / "lane_lean.py", "--lean-path", lib, *args)
        else:
            emit("env", f"LEAN_PATH={lib}:{modules}", *args)

    def build(name: str) -> None:
        package = name.split(".")[0]
        if package in ("Init", "Lean", "Std") or name in seen:
            return
        seen.add(name)
        rel = Path(*name.split(".")).with_suffix(".lean")
        if modules is not None and package in ("Pipeline", "Surface", "TypedTLA"):
            return  # Hosted callers have already built the production imports.
        base = next(d for d in (HERE, HERE.parent / "f0029", FORMAL / package)
                    if (d / rel).is_file())
        source = base / rel
        for dep in re.findall(r"^import (\w[\w.]*)", source.read_text(), re.MULTILINE):
            build(dep)
        target = lib / rel.with_suffix(".olean")
        emit("mkdir", "-p", target.parent)
        compile_module(base, source, target)

    build("Suffix")
    build("Observe")
    for side in ("Original", "Shared", "Drop", "Move"):
        directory = matrix / side
        source = directory / f"{side}.lean"
        emit("mkdir", directory)
        emit("cp", HERE / source.name, source)
        emit("cd", directory)
        compile_module(directory, source, source.with_suffix(".olean"))
    emit("cd", ROOT)
    emit("just", "experimental-specialization-check", matrix)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--hosted-modules")
    parser.add_argument("--start", type=int, default=0)
    parser.add_argument("--count", type=int, default=0)
    args = parser.parse_args()
    plan(args.out, args.hosted_modules, args.start, args.count)
