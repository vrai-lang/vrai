"""CI only. Consume the installed verifier's theorem for both retained Rust captures."""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

# Ordered module closures of the eight test-only theorem statements.
# Definition contents are bound separately by the installer source map.
STATEMENTS = "513321084c57e896072e83fb046a829b5b58dc9eb4a84057ea67506dfdf27ce4"
HERE = Path(__file__).resolve().parent
require = runpy.run_path(str(HERE / "rust_search_stage.py"))["require"]


def missing_successor(checker: Path, capture: Path) -> None:
    packet = json.loads(capture.read_bytes())
    require(packet["distinct"] == len(packet["cover"]) == 3, "expected a three-state capture")
    # Retain initialization and its first successor. Repair the count, so a
    # structural mismatch cannot stand in for checking the remaining edge.
    # Only the final state of this fixture has x = 1. Capture order is immaterial.
    final, = [row for row in packet["cover"] if row["Struct"][1][0] == {"Int": 1}]
    packet["cover"].remove(final)
    packet["distinct"] = 2
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "rust-run.json").write_text(json.dumps(packet))
        child = subprocess.run([sys.executable, "-IB", checker / "rust_search_check.py"],
                               cwd=work, capture_output=True, timeout=1200)
        require(child.returncode == 1 and not child.stdout and not (work / "claim.json").exists()
                and b"RustSearchReadiness exit 1:" in child.stderr
                and b"error: cover not closed" in child.stderr,
                f"missing successor: unexpected checker response {child.stderr[-1500:]!r}")
    print("rejected missing successor with adjusted count: cover not closed", flush=True)


def reading_sources(modules: Path) -> dict[str, Path]:
    # These extra imports stay outside the installed checker and its manifest.
    parser = runpy.run_path(str(HERE.parent / "semantics/firewall.py"))
    parser["COMMANDS"].add("run_cmd")
    audit = runpy.run_path(str(HERE / "rust_imports.py"))
    inputs: dict[str, Path] = {}

    def visit(name: str) -> None:
        stem = name.replace(".", "/")
        if (modules / (stem + ".olean")).is_file() or stem in inputs:
            return
        path = audit["source"](name, HERE)
        for dep in sorted(audit["project"](parser["imports"](path.read_text()))):
            visit(dep)
        inputs[stem] = path

    visit("RustSearchReading")
    return inputs


def receipts(checker: Path, captures: Path, work: Path) -> None:
    verify = runpy.run_path(str(checker / "rust_search_check.py"))["verify"]
    lean, = (checker / "tools").read_text().splitlines()
    shared = work / "reading"
    shutil.copytree(checker / "modules", shared)
    for stem, source in reading_sources(shared).items():
        path = shared / (stem + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, path)
        flags = ["-DwarningAsError=true"] if stem.startswith("RustSearch") else []
        subprocess.run([lean, "-j1", "-M16384", *flags, "-o", stem + ".olean", stem + ".lean"],
                       cwd=shared, env={"LEAN_PATH": str(shared)}, check=True)
    for model in ("one_proc", "two_procs"):
        folder = work / model
        folder.mkdir()
        data = (captures / model / "rust-run.json").read_bytes()
        result = verify(folder, data)
        expected = (dict(kind="closure", entries=3) if model == "one_proc" else
                    dict(kind="invariant", name="State::no_lost_update", occurrence=0,
                         slot=0, traceStates=5))
        reply = dict(model=model, run=json.loads(data)["requested"]["run"], result=expected)
        require(json.dumps(result, sort_keys=True) == json.dumps(reply, sort_keys=True),
                "rendered result differs from expected capture")
        # Import Run.verified from this exact proof. The CI theorem calls
        # verified.receipt and checks the expected production reading.
        for leaf in ("RustSearchReceiptControls", "RustSearchStatements"):
            src = leaf + ".lean"
            shutil.copyfile(HERE / src, folder / src)
            subprocess.run([lean, "-j1", "-M16384", "-DwarningAsError=true",
                            "-o", leaf + ".olean", src], cwd=folder,
                           env={"LEAN_PATH": f"{folder}:{shared}"}, check=True)
        require(sha256((folder / "statements.json").read_bytes()).hexdigest() == STATEMENTS,
                f"{model}: unexpected statement dependencies")
        print(f"{model}: derived ReceiptFor from Run.verified", flush=True)


if __name__ == "__main__":
    installation, captures = (Path(arg).resolve(strict=True) for arg in sys.argv[1:])
    checker = installation / "checker"
    missing_successor(checker, captures / "one_proc/rust-run.json")
    with TemporaryDirectory() as tmp:
        receipts(checker, captures, Path(tmp))
