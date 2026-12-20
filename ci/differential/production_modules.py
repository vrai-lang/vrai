#!/usr/bin/env python3
"""Build the production `pipeline verdict` modules on top of an F0029 installation.

usage: production_modules.py RUNNER INSTALLATION OUT [--plan]

The installed driver already carries the production checker and translator up to
`Pipeline.Surface.Tr.Model`. The differential's production backend evaluates the same
`verdictLine` that `pipeline verdict` prints, so it also needs `Pipeline.Surface.Cli` and
`Pipeline.Surface.Tr.Accept`. This copies INSTALLATION/proof-only/modules to OUT and compiles
the missing transitive imports there, one guarded stock-Lean leaf at a time, in dependency
order. Nothing in the installation changes. `--plan` prints the leaves without compiling.
"""
import argparse
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import backends  # noqa: E402

FORMAL = Path(__file__).resolve().parents[2] / "formal"
PACKAGES = ("Pipeline", "TypedTLA", "Surface", "SpockIR", "Cert", "Composed")
# Accept first: its closure suffices for a fallback if a Cli-only leaf fails.
ROOTS = ("Pipeline.Surface.Tr.Accept", "Pipeline.Surface.Cli")
CORE = ("Init", "Lean", "Std", "Lake")
PYTHON = sys.executable
IMPORT = re.compile(r"^import\s+(\S+)")


def source_of(module: str) -> tuple[Path, Path]:
    """The package directory and the source file of an in-repo module."""
    relative = Path(*module.split(".")).with_suffix(".lean")
    for package in PACKAGES:
        if (FORMAL / package / relative).is_file():
            return FORMAL / package, relative
    raise SystemExit(f"no source for {module}")


def plan(have: Path) -> list[tuple[str, Path, Path]]:
    """Missing modules in post-order: every import before the module that needs it."""
    seen: set[str] = set()
    order: list[tuple[str, Path, Path]] = []

    def visit(module: str) -> None:
        if module in seen or module.split(".")[0] in CORE:
            return
        seen.add(module)
        if (have / Path(*module.split("."))).with_suffix(".olean").is_file():
            return
        package, relative = source_of(module)
        for line in (package / relative).read_text().splitlines():
            if m := IMPORT.match(line):
                visit(m.group(1))
        order.append((module, package, relative))

    for root in ROOTS:
        visit(root)
    return order


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("runner", type=Path)
    ap.add_argument("installation", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--plan", action="store_true")
    a = ap.parse_args()
    if not backends.trusted_runner(a.runner):
        raise SystemExit("expected an absolute delivery-v2/lane_lean.py or ci/guard/linux_lean.py")
    installed = a.installation / "proof-only" / "modules"
    if not (installed / "Pipeline" / "Surface" / "Tr" / "Model.olean").is_file():
        raise SystemExit(f"{installed}: not an installed driver with production modules")
    leaves = plan(installed)
    if a.plan:
        for module, _, _ in leaves:
            print(module)
        print(f"{len(leaves)} leaves")
        return 0
    if a.out.exists():
        raise SystemExit(f"{a.out} exists")
    modules = a.out / "modules"
    shutil.copytree(installed, modules)
    version = (FORMAL / "Pipeline" / "lean-toolchain").read_text().strip().split(":")[-1]
    lean = Path.home() / f".elan/toolchains/leanprover--lean4---{version}/bin/lean"
    log = (a.out / "build.jsonl").open("w")
    for index, (module, package, relative) in enumerate(leaves, 1):
        target = (modules / relative).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        proc = subprocess.run([PYTHON, "-B", str(a.runner), "--lean-path", str(modules),
                               str(lean), "-j1", "-M16384", "-o", str(target), str(relative)],
                              cwd=package, capture_output=True, text=True)
        row = {"module": module, "exit": proc.returncode, "index": index, "of": len(leaves)}
        for line in proc.stdout.splitlines():
            if line.startswith('{"exit":'):
                row["guard"] = json.loads(line)
        log.write(json.dumps(row) + "\n")
        log.flush()
        print(f"[{index}/{len(leaves)}] {module} exit={proc.returncode}", flush=True)
        if proc.returncode != 0 or not target.is_file():
            sys.stderr.write(proc.stdout[-4000:] + proc.stderr[-4000:])
            return 1
    print(f"built {len(leaves)} production leaves into {modules}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
