"""CI only. Consume the installed verifier's theorem on each retained Rust capture."""
from __future__ import annotations

from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
require = runpy.run_path(str(HERE / "rust_search_stage.py"))["require"]


def refuse(checker: Path, packet: dict, label: str, reason: str) -> None:
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / "rust-run.json").write_text(json.dumps(packet))
        child = subprocess.run([sys.executable, "-IB", checker / "rust_search_check.py"],
                               cwd=work, capture_output=True, timeout=1200)
        require(child.returncode == 1 and not child.stdout and not (work / "claim.json").exists()
                and b"RustSearchReadiness exit 1:" in child.stderr
                and ("error: " + reason).encode() in child.stderr,
                f"{label}: unexpected checker response {child.stderr[-1500:]!r}")
    print(f"rejected {label}: {reason}", flush=True)


def corruptions(checker: Path, captures: Path) -> None:
    packet = json.loads((captures / "one_proc/rust-run.json").read_bytes())
    require(packet["distinct"] == len(packet["cover"]) == 3, "expected a three-state capture")
    # Remove a noninitial successor and repair the count in both closures.
    final, = [row for row in packet["cover"] if row["Struct"][1][0] == {"Int": 1}]
    packet["cover"].remove(final)
    packet["distinct"] = 2
    refuse(checker, packet, "missing successor with adjusted count", "cover not closed")

    data = json.loads((captures / "three_rms/rust-run.json").read_bytes())
    require(data["distinct"] == len(data["cover"]) == 34, "expected a 34-state capture")
    missing = deepcopy(data)
    # All managers Committed, regardless of the order of states or map entries.
    committed, = [row for row in missing["cover"] if all(
        state == {"Ctor": [1, 2, []]} for _, state in row["Struct"][1][0]["Map"])]
    missing["cover"].remove(committed)
    missing["distinct"] = 33
    refuse(checker, missing, "missing commit with adjusted count", "cover not closed")
    changed = deepcopy(data)
    request, = changed["requests"]
    request["key"]["occurrence"] += 1
    refuse(checker, changed, "changed tcommit occurrence", "declaration mismatch at request 0")
    # Make every outer selector agree while retaining the actual graph and executed IR.
    wrong = deepcopy(data)
    for key in ("requested", "observed"):
        wrong[key]["model"] = "one_proc"
    wrong["options"] = packet["options"]
    wrong["requests"][0]["key"]["model"]["binding"]["model"] = "one_proc"
    refuse(checker, wrong, "wrong family selection", "wrong model, entry or IR layout")
    # Preserve graph, selection, cover and agreement between both identities.
    altered = deepcopy(data)
    require(altered["settings"]["workers"] == 1, "expected the strict worker count")
    altered["settings"]["workers"] = 2
    settings = json.dumps(altered["settings"], sort_keys=True, separators=(",", ":")).encode()
    for key in ("requested", "observed"):
        altered[key]["settings"] = sha256(settings).hexdigest()
    refuse(checker, altered, "changed tcommit settings", "unsupported search or incomplete observation")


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


def family_inputs(checker: Path, work: Path) -> None:
    """Check the actual proof consumed by the downstream receipt tests."""
    plan = json.loads((checker / "front/family/plan.json").read_bytes())
    bundle = checker / "bundle"
    expected = set()
    if bundle.is_dir():
        for path in ("surface.json", "selection"):
            require((work / path).read_bytes() == (bundle / path).read_bytes(),
                    "expected the unchanged installed tcommit model")
        expected = set(plan["bundle"])
    modules = {*plan["local"], "RustSearchVerify", "RustSearchReadiness"}
    reused = {n for n in modules if not (work / (n + ".lean")).exists()}
    require(reused == expected, "unexpected family proof reuse")
    for name in modules:
        obj = name + ".olean"
        require((work / obj).is_file(), f"missing proof object {obj}")
        if name in reused:
            require((work / obj).read_bytes() == (bundle / "modules" / obj).read_bytes(),
                    f"wrong family proof object {obj}")
    print(f"three_rms: {len(reused)} reused, {len(modules - reused)} fresh proof modules")


def receipts(checker: Path, captures: Path, work: Path) -> None:
    audit = runpy.run_path(str(HERE.parents[2] / "ci/experimental/f0029/gate.py"))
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
    results = {
        "one_proc": dict(kind="closure", entries=3),
        "two_procs": dict(kind="invariant", name="State::no_lost_update", occurrence=0,
                          slot=0, traceStates=5),
        "three_rms": dict(kind="closure", entries=34),
    }
    for model, expected in results.items():
        folder = work / model
        folder.mkdir()
        data = (captures / model / "rust-run.json").read_bytes()
        result = verify(folder, data)
        if model == "three_rms":
            family_inputs(checker, folder)
        reply = dict(model=model, run=json.loads(data)["requested"]["run"], result=expected)
        require(json.dumps(result, sort_keys=True) == json.dumps(reply, sort_keys=True),
                "rendered result differs from expected capture")
        # Import Run.verified from this exact proof. The CI theorem calls
        # verified.receipt and checks the expected production reading.
        for leaf in ("RustSearchReceiptControls", "RustSearchStatements"):
            src = leaf + ".lean"
            control = ("RustFamilyReceiptControls.lean"
                       if model == "three_rms" and leaf == "RustSearchReceiptControls" else src)
            shutil.copyfile(HERE / control, folder / src)
            subprocess.run([lean, "-j1", "-M16384", "-DwarningAsError=true",
                            "-o", leaf + ".olean", src], cwd=folder,
                           env={"LEAN_PATH": f"{folder}:{shared}"}, check=True)
        audit["check_statements"](folder / "statements.json")
        print(f"{model}: derived ReceiptFor from Run.verified", flush=True)


if __name__ == "__main__":
    installation, captures = (Path(arg).resolve(strict=True) for arg in sys.argv[1:])
    runpy.run_path(str(HERE / "rust_search_readiness.py"))["intact"](installation)
    checker = installation / "checker"
    corruptions(checker, captures)
    with TemporaryDirectory() as tmp:
        receipts(checker, captures, Path(tmp))
