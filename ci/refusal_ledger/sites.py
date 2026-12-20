"""Run the accepted scope classifier over every model of one snapshot (#536).

The corpus is read from `git archive` of the inventory's revision, exported by the
inventory's own `surface_ast_dump` (its digest must match), and classified by one Lean
process that writes every failing site of every model. Nothing from a translator or a
checker is read.

    sites.py SNAPSHOT.json DUMP RUNNER SCOPE_OUT OUT.jsonl
"""

from __future__ import annotations

from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT / "ci/baseline"))

from inventory import CORPUS, SCRATCH, InventoryError, git, load, require, sha256  # noqa: E402

LEAF = ROOT / "formal/experimental/scope/ScopeSites.lean"
TOOLCHAIN = ROOT / "formal/TypedTLA/lean-toolchain"


def lean_binary() -> str:
    version = TOOLCHAIN.read_text().strip().split(":")[-1]
    return str(Path.home() / f".elan/toolchains/leanprover--lean4---{version}/bin/lean")


def classify(snapshot: Path, dump: Path, runner: Path, scope_out: Path, out: Path) -> int:
    inv = load(snapshot)
    require(sha256(dump.read_bytes()) == inv.dump_sha256, "dump binary differs from the inventory's exporter")
    require(not out.exists(), f"{out} exists")
    require(runner.name == "lane_lean.py" and runner.parent.name == "delivery-v2", "runner must be the lane guard")
    require((scope_out / "ScopeReceipt.olean").exists(), "scope_out lacks a built classifier")
    with tempfile.TemporaryDirectory(dir=SCRATCH) as tmp:
        work = Path(tmp)
        subprocess.run(["tar", "-xf", "-"], input=git("archive", inv.revision, *CORPUS), cwd=work, check=True)
        root = work / "spock"
        graphs = subprocess.run([str(dump), *inv.entries], cwd=root, capture_output=True, check=True).stdout
        require(len(graphs.splitlines()) == len(inv.entries), "exporter returned a different number of graphs")
        (work / "manifest.jsonl").write_bytes(graphs)
        shutil.copyfile(LEAF, work / "ScopeSites.lean")
        done = subprocess.run(
            [sys.executable, "-B", str(runner), "--lean-path", f"{work}:{scope_out}", lean_binary(), "-j1",
             "-M16384", "-DwarningAsError=true", "ScopeSites.lean"], cwd=work, capture_output=True, text=True)
        require(done.returncode == 0, f"classifier leaf failed:\n{done.stdout[-2000:]}\n{done.stderr[-2000:]}")
        text = (work / "sites.jsonl").read_text()
    out.write_text(text)
    return len(text.splitlines())


if __name__ == "__main__":
    if len(sys.argv) != 6:
        sys.exit(__doc__)
    try:
        n = classify(*(Path(a).resolve() for a in sys.argv[1:6]))
    except InventoryError as error:
        sys.exit(f"sites: {error}")
    print(f"{n} models classified")
