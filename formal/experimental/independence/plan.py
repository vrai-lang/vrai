"""Emit a sequential, single-checkout SI-05 build for the experimental just recipe."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import shlex

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1]
ROOT = FORMAL.parent
TOOLCHAIN = (FORMAL / "Pipeline/lean-toolchain").read_text().strip()
DISCOVERY = HERE / "SpecializationDiscovery.just"
CHALLENGE = HERE / "SpecializationChallenge.just"


def emit(*args: str | Path) -> None:
    print(shlex.join(map(str, args)))


def plan(out: Path, start: int, count: int, binaries: Path | None) -> None:
    if not out.is_absolute() or out.exists() or out.is_symlink():
        raise SystemExit("expected a fresh absolute output directory")
    if start < 0 or count < 0:
        raise SystemExit("expected a nonnegative seed and family count")
    base = out / "baseline"
    matrix = base / "matrix"
    lib = base / "lib"
    controls = out / "controls"
    seen: set[str] = set()

    def compile_one(name: str, source: Path, directory: Path) -> None:
        rel = Path(*name.split("."))
        target = lib / rel.with_suffix(".olean")
        flags = ["-DwarningAsError=true"] if directory == HERE else []
        emit("mkdir", "-p", target.parent)
        emit("env", f"ELAN_TOOLCHAIN={TOOLCHAIN}", f"LEAN_PATH={lib}",
             "lean", "-j1", "-M16384", *flags, "-R", directory, "-o", target, source)

    def build(name: str) -> None:
        package = name.split(".")[0]
        if package in ("Init", "Lean", "Std") or name in seen:
            return
        seen.add(name)
        rel = Path(*name.split(".")).with_suffix(".lean")
        directory = next(d for d in (HERE, HERE.parent / "f0029", FORMAL / package)
                         if (d / rel).is_file())
        source = directory / rel
        for dep in re.findall(r"^import (\w[\w.]*)", source.read_text(), re.MULTILINE):
            build(dep)
        compile_one(name, source, directory)

    def run(name: str, cwd: Path) -> None:
        # Each executable leaf gets its own working directory and no shared olean.
        emit("cd", cwd)
        emit("env", f"ELAN_TOOLCHAIN={TOOLCHAIN}", f"LEAN_PATH={lib}",
             "lean", "-j1", "-M16384", "-DwarningAsError=true", "-R", HERE, HERE / f"{name}.lean")
        seen.add(name)

    print("set -euo pipefail")
    emit("cd", ROOT)
    emit("mkdir", out)
    emit("mkdir", base)
    emit("just", "fuzz-test")
    if binaries is None:
        emit("cd", ROOT / "spock")
        for crate, kind, name in (("spock-cli", "--bin", "spock"),
                                  ("spock_types", "--example", "ast_dump")):
            emit("cargo", "build", "--locked", "-p", crate, kind, name, "--target-dir", out / "target")
        binaries = out / "target/debug"
        emit("cd", ROOT)
    emit("cp", binaries / "spock", base / "spock")
    emit("cp", binaries / "examples/ast_dump", base / "ast_dump")
    emit("just", "experimental-specialization-prepare", matrix, base / "spock", base / "ast_dump",
         str(start), str(count))
    build("Suffix")
    build("Observe")
    for side in ("Original", "Shared", "Drop", "Move"):
        emit("mkdir", matrix / side)
        run(side, matrix / side)
    emit("cd", ROOT)
    emit("just", "experimental-specialization-check", matrix)

    # Audit the structural theorem before loading any closed family tables.
    for gate in ("StructuralGate", "Audit", "ChainGate", "GeneralGate", "DiscoveryGate"):
        build("Specialization" + gate)
    emit("just", "--justfile", DISCOVERY, "inputs", matrix, base)
    for fixture in ("qualified", "pending"):
        emit("just", "--justfile", DISCOVERY, fixture, base / "ast_dump", base)
    run("SpecializationDiscoveryRun", base)
    emit("just", "--justfile", DISCOVERY, "compare", matrix, base)

    emit("just", "--justfile", CHALLENGE, "inputs", base / "ast_dump", controls)
    build("SpecializationChallengeCorrupt")
    for case in ("budgets", "references", "allocations", "shared", "drop", "extra", "move", "fallback"):
        emit("echo", "Control", case)
        emit("mkdir", controls / case)
        run("SpecializationChallengeRun", controls / case)

    emit("python3", "-IB", HERE / "sealed.py", "stage", out)
    for label in ("original", "reordered", "nested"):
        run("SpecializationDiscoverySealed", out / label)
    emit("python3", "-IB", HERE / "sealed.py", "judge", out)
    missing = {p.stem for p in HERE.glob("*.lean")} - seen
    if missing:
        raise SystemExit(f"missing gate imports: {sorted(missing)}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("start", type=int)
    parser.add_argument("count", type=int)
    parser.add_argument("--binaries", type=Path, help="prebuilt release directory for CI")
    args = parser.parse_args()
    plan(args.out, args.start, args.count, args.binaries.resolve() if args.binaries else None)
