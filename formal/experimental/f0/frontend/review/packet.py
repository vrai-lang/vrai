"""Rebuild an unsigned proposal in a fresh directory. Never update reviewed pins."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "contract-design"))
import bench  # noqa: E402 - load the sibling contract-design benchmark.

LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.0/bin/lean"


def digest(path: Path) -> str:
    return sha256(path.read_bytes()).hexdigest()


def write(path: Path, data: object) -> None:
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")


def build(out: Path, tools: Path, runner: Path, legacy: Path) -> None:
    lib = out / "lib"
    (lib / "Surface").mkdir(parents=True)
    modules = set((HERE / "statement.modules").read_text().splitlines())
    modules.update({"CanonicalEngines", "SemCheck", "SourceFamily", "B0V1Inventory"})
    sources = {}
    for directory, names in bench.GROUPS:
        for name in names.split():
            module = "Surface." + name if directory.endswith("/Surface") else name
            if module not in modules:
                continue
            src = (bench.HERE / directory / f"{name}.lean").resolve()
            stem = module.replace(".", "/")
            dest = lib / (stem + ".lean")
            shutil.copyfile(src, dest)
            sources[str(src.relative_to(bench.ROOT))] = digest(dest)
            bench.build(LEAN, lib, lib, stem)
    if len(sources) != len(modules):
        raise ValueError("unbuilt module")
    for name in ("statement.modules", "Inspect.lean", "Refusals.lean", "profile.conf"):
        shutil.copyfile(HERE / name, out / name)
    for name in ("Refusals", "Inspect"):
        bench.build(LEAN, lib, out, name)
    write(out / "sources.json", sources)
    # Lean selects a single directory for Surface.*. Keep our newly compiled
    # Syntax and supply the remaining reference objects for D1's second process.
    for path in (legacy / "Surface").iterdir():
        dest = lib / "Surface" / path.name
        if not dest.exists():
            dest.symlink_to(path)
    shutil.copyfile(tools / "b0-legacy.list", out / "b0-legacy.list")
    with (out / "audit.log").open("w") as log:
        subprocess.run([sys.executable, "-B", tools / "dep_audit.py", "audit", runner,
                        f"{lib}:{legacy}", out / "profile.conf", out / "d1", "--inventory"],
                       stdout=log, stderr=subprocess.STDOUT, check=True)


def freeze(out: Path, tools: Path) -> None:
    inventory = out / "d1/inventory.txt"
    rows = [line.split("\t") for line in inventory.read_text().splitlines()]
    counts = Counter(row[0] for row in rows if not row[0].startswith("#"))
    legacy = (out / "d1/run/legacy.txt").read_text().splitlines()
    statements = [s for s in (out / "d1/run/report.txt").read_text().splitlines()
                  if s.startswith("statement\t")]
    if (counts["copy"] or counts["forbidden"] or counts["root"] != 7 or
            len(statements) != 7 or inventory.read_bytes() != (out / "candidate.inventory").read_bytes()):
        raise ValueError("invalid D1 report")
    (out / "statements.tsv").write_text("\n".join(sorted(statements)) + "\n")
    # Present all transitive project imports beside the seven statement types.
    # D1's full inventory also includes every core import.
    groups = {}
    for row in rows:
        if row[0] == "import" and row[2].split(".")[0] not in {"Init", "Std", "Lean"}:
            groups.setdefault(row[1], []).append(row[2])
    write(out / "imports.json", groups)
    sources = json.loads((out / "sources.json").read_text())
    for src, expected in sources.items():
        if digest(bench.ROOT / src) != expected:
            raise ValueError(f"source drift during build: {src}")
    pins = {
        "status": "unsigned, inactive",
        "inputs": sources,
        "audit": {name: digest(out / name) for name in (
            "statements.tsv", "imports.json", "statement.modules", "Inspect.lean", "Refusals.lean",
            "profile.conf", "b0-legacy.list", "d1/inventory.txt")},
        "tools": {name: digest(tools / name) for name in ("dep_audit.py", "DepAudit.lean")},
        "frozen": {name: digest(HERE / "../../../b0dep/b0-v1-source" / name)
                   for name in ("b0_safe.inventory", "b0_bad.inventory")},
        "roots": json.loads((out / "roots.json").read_text()),
        "legacy": sha256("\n".join(sorted(legacy)).encode()).hexdigest(),
        "counts": dict(counts),
    }
    write(out / "proposal.json", pins)
    if pins != json.loads((HERE / "pins.json").read_text()):
        raise ValueError("unsigned profile changed, inspect proposal.json")
    for name in ("statements.tsv", "imports.json"):
        if digest(out / name) != digest(HERE / name):
            raise ValueError(f"stale review copy: {name}")
    print("Unsigned proposal matches pins, no activation")


if __name__ == "__main__":
    output, tools, runner, legacy = (Path(arg).resolve() for arg in sys.argv[1:])
    output.mkdir()
    build(output, tools, runner, legacy)
    freeze(output, tools)
