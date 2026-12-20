"""CI only. Consume the installed verifier's theorem on each retained Rust capture."""
from __future__ import annotations

from collections.abc import Iterator
from copy import deepcopy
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


def b0_mutations(captures: Path) -> Iterator[tuple[dict, str, str]]:
    safe = json.loads((captures / "b0_safe/rust-run.json").read_bytes())
    bad = json.loads((captures / "b0_bad/rust-run.json").read_bytes())
    require(safe["cover"] == bad["rows"] and len(safe["cover"]) == 2,
            "expected the same initial state and swap")
    missing = deepcopy(safe)
    missing["cover"].pop()
    missing["distinct"] = 1
    yield missing, "B0 omitted successor", "cover not closed"
    short = deepcopy(bad)
    short["rows"].pop()
    yield short, "B0 omitted failing state", "no final invariant failure"
    changed = deepcopy(bad)
    changed["requests"][1]["key"]["occurrence"] = 0
    yield changed, "B0 collapsed occurrence", "declaration mismatch at request 1"
    site = deepcopy(bad)
    site["requests"][0]["key"]["origin"]["setting"]["site"]["lo"] += 1
    yield site, "B0 changed declaration site", "declaration mismatch at request 0"
    wrong = deepcopy(bad)
    wrong["origin"] = safe["requested"]
    yield wrong, "B0 foreign source", "missing or foreign trace"
    altered = deepcopy(safe)
    ir = altered["program"]
    # Replace the first old-state read with the other well-typed Boolean field.
    body = ir["actions"][ir["model"]["next"]]["body"]["Yield"]["kind"]
    read = body["Struct"][1][0]["kind"]["Field"]
    require(read[1] == 1, "expected east as the first simultaneous assignment")
    read[1] = 0
    yield altered, "B0 changed IR field", "F0020 lowering mismatch"


def b0_corruptions(checker: Path, captures: Path) -> None:
    for packet, label, reason in b0_mutations(captures):
        refuse(checker, packet, label, reason)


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


def crossed_b0(captures: Path, work: Path, shared: Path, lean: str, audit: dict) -> None:
    # Reuse a valid closure and its entire proof. Change only the invocation
    # nonce on both sides of the wire, preserving all rows and requests.
    original = work / "b0_safe"
    trial = work / "crossed"
    trial.mkdir()
    packet = json.loads((original / "rust-run.json").read_bytes())
    nonce = json.loads((captures / "b0_bad/rust-run.json").read_bytes())["requested"]["run"]
    require(nonce != packet["requested"]["run"], "expected a different invocation")
    packet["requested"]["run"] = packet["observed"]["run"] = nonce
    (trial / "rust-run.json").write_text(json.dumps(packet))
    name = "RustSearchVerify"
    src = name + ".lean"
    shutil.copyfile(original / src, trial / src)
    child = subprocess.run([lean, "-j1", "-M16384", "-DwarningAsError=true", src],
                           cwd=trial, env={"LEAN_PATH": f"{original}:{shared}"},
                           capture_output=True, text=True, timeout=1200)
    audit["check_result"](name, child.returncode, child.stdout + child.stderr, True)
    require(not (trial / "claim.json").exists(), "crossed B0 proof issued a claim")


def receipts(checker: Path, captures: Path, work: Path) -> None:
    audit = runpy.run_path(str(HERE.parents[2] / "ci/experimental/f0029/gate.py"))
    consumer = runpy.run_path(str(checker / "rust_search_check.py"))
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
        "b0_safe": dict(kind="closure", entries=2),
        "b0_bad": dict(kind="invariant", name="Lamps::daylight", occurrence=2,
                       slot=2, traceStates=2),
        "one_proc": dict(kind="closure", entries=3),
        "two_procs": dict(kind="invariant", name="State::no_lost_update", occurrence=0,
                          slot=0, traceStates=5),
        "three_rms": dict(kind="closure", entries=34),
        "singleton_safe": dict(kind="closure", entries=1),
        "singleton_bad": dict(kind="invariant", name="State::terminated", occurrence=0,
                              slot=0, traceStates=1),
    }
    controls = {
        "b0_safe": "RustB0ReceiptControls",
        "b0_bad": "RustB0ReceiptControls",
        "three_rms": "RustFamilyReceiptControls",
        "singleton_safe": "RustSingletonReceiptControls",
        "singleton_bad": "RustSingletonReceiptControls",
    }
    for model, expected in results.items():
        folder = work / model
        folder.mkdir()
        data = (captures / model / "rust-run.json").read_bytes()
        if model in ("b0_safe", "b0_bad"):
            result = consumer["verify"](folder, data)
        else:
            # Regress the historical theorem on withheld inputs without a claim.
            try:
                consumer["verify"](folder, data)
            except ValueError as exc:
                require(str(exc) == "unsupported: nested action continuation (#608)", str(exc))
            else:
                raise ValueError(f"{model}: verifier admitted a bound action")
            result = consumer["prove"](folder, data, (folder / "proposal.json").read_bytes())
        require(not (folder / "claim.json").exists(), "proof regression issued a claim")
        reply = dict(model=model, run=json.loads(data)["requested"]["run"], result=expected)
        require(json.dumps(result, sort_keys=True) == json.dumps(reply, sort_keys=True),
                "rendered result differs from expected capture")
        # Import Run.verified from this exact proof. The CI theorem calls
        # verified.receipt and checks the expected production reading.
        receipt = controls.get(model, "RustSearchReceiptControls")
        for leaf, control in (("RustSearchReceiptControls", receipt),
                              ("RustSearchStatements", "RustSearchStatements")):
            src = leaf + ".lean"
            shutil.copyfile(HERE / (control + ".lean"), folder / src)
            subprocess.run([lean, "-j1", "-M16384", "-DwarningAsError=true",
                            "-o", leaf + ".olean", src], cwd=folder,
                           env={"LEAN_PATH": f"{folder}:{shared}"}, check=True)
        audit["check_statements"](folder / "statements.json")
        print(f"{model}: derived ReceiptFor from Run.verified", flush=True)
    crossed_b0(captures, work, shared, lean, audit)


if __name__ == "__main__":
    installation, captures = (Path(arg).resolve(strict=True) for arg in sys.argv[1:])
    checker = installation / "checker"
    corruptions(checker, captures)
    b0_corruptions(checker, captures)
    with TemporaryDirectory() as tmp:
        receipts(checker, captures, Path(tmp))
