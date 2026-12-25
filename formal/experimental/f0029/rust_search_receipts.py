"""CI only. Consume the installed verifier's theorem on each retained Rust capture."""
from __future__ import annotations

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


def corruptions(checker: Path, captures: Path) -> None:
    dead = json.loads((captures / "halt/rust-run.json").read_bytes())
    rows = dead["rows"]
    require(dead["kind"] == "deadlock" and dead["exit"] == 11 and len(rows) == 3,
            "missing original blocked trace")
    invalid = "invalid mandatory deadlock trace"
    refuse(checker, dict(dead, schema="vrai.rust-search/1"), "legacy deadlock", "invalid wire record")
    refuse(checker, dict(dead, name="State::bounded"), "predicate on deadlock", invalid)
    refuse(checker, dict(dead, origin=None), "missing blocked origin", invalid)
    refuse(checker, dict(dead, cover=rows), "cover on deadlock", invalid)
    refuse(checker, dict(dead, mandatory=dead["mandatory"][:-1]),
           "missing blocked obligation", "missing requests or mandatory checks")
    off = deepcopy(dead)
    off["program"]["model"]["deadlock"] = False
    off["mandatory"].pop()
    refuse(checker, off, "disabled blocked replay", invalid)
    for label, changed in (("skipped edge", rows[::2]), ("reversed trace", rows[::-1]),
                           ("enabled endpoint", rows[:-1])):
        refuse(checker, dict(dead, rows=changed), label, "IR deadlock replay")
    live = json.loads((captures / "mc/rust-run.json").read_bytes())
    require(live["program"]["model"]["deadlock"] is True and
            live["mandatory"] == ["initialization", "type_checks", "deadlock"],
            "expected enabled policy")
    short = deepcopy(live)
    successor, = [row for row in short["cover"] if row["Struct"][1] ==
                  [{"Int": 1}, {"Int": 0}, {"Int": 0}]]
    short["cover"].remove(successor)
    short["distinct"] = 3
    refuse(checker, short, "missing handshake successor", "cover not closed")
    disabled = deepcopy(live)
    disabled["mandatory"].pop()
    refuse(checker, disabled, "dropped deadlock", "missing requests or mandatory checks")
    disabled["program"]["model"]["deadlock"] = False
    refuse(checker, disabled, "disabled IR and matching inventory", "F0020 lowering mismatch")
    refuse(checker, dict(live, requests=[]), "empty inventory", "missing requests or mandatory checks")
    refuse(checker, dict(live, exit=11, kind="deadlock"), "untyped deadlock",
           "invalid wire record")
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
    controls = work / "controls"
    controls.mkdir()
    shutil.copyfile(HERE.parent / "deadlock/ClosureControls.lean", controls / "ClosureControls.lean")
    for model in ("halt", "mc", "one_proc", "two_procs", "three_rms"):
        (controls / model).mkdir()
        shutil.copyfile(captures / model / "rust-run.json", controls / model / "rust-run.json")
    subprocess.run([lean, "-j1", "-M16384", "-DwarningAsError=true", "ClosureControls.lean"],
                   cwd=controls, env={"LEAN_PATH": str(shared)}, check=True)
    results = {
        "halt": dict(kind="deadlock", traceStates=3),
        "one_proc": dict(kind="closure", entries=3),
        "mc": dict(kind="closure", entries=4),
        "two_procs": dict(kind="invariant", name="State::no_lost_update", occurrence=0,
                          slot=0, traceStates=5),
        "three_rms": dict(kind="closure", entries=34),
    }
    for model, expected in results.items():
        folder = work / model
        folder.mkdir()
        data = (captures / model / "rust-run.json").read_bytes()
        if model == "halt":
            result = consumer["verify"](folder, data)
        else:
            # The installed verifier must refuse even when invoked directly.
            try:
                consumer["verify"](folder, data)
            except ValueError as exc:
                require(str(exc) == "unsupported: nested action continuation (#608)", str(exc))
            else:
                raise ValueError(f"{model}: verifier admitted a bound action")
            # Historical theorem regression only. No runtime claim is issued.
            result = consumer["prove"](folder, data, (folder / "proposal.json").read_bytes())
        require(not (folder / "claim.json").exists(), "unexpected claim")
        reply = dict(model=model, run=json.loads(data)["requested"]["run"], result=expected)
        require(json.dumps(result, sort_keys=True) == json.dumps(reply, sort_keys=True),
                "rendered result differs from expected capture")
        # Import Run.verified from this exact proof. The CI theorem calls
        # verified.receipt and checks the expected production reading.
        for leaf in ("RustSearchReceiptControls", "RustSearchStatements"):
            src = leaf + ".lean"
            control = src
            if leaf == "RustSearchReceiptControls":
                control = {"halt": "../deadlock/RustDeadlockReceiptControls.lean",
                           "mc": "RustScalarReceiptControls.lean",
                           "three_rms": "RustFamilyReceiptControls.lean"}.get(model, src)
            shutil.copyfile(HERE / control, folder / src)
            subprocess.run([lean, "-j1", "-M16384", "-DwarningAsError=true",
                            "-o", leaf + ".olean", src], cwd=folder,
                           env={"LEAN_PATH": f"{folder}:{shared}"}, check=True)
        audit["check_statements"](folder / "statements.json")
        print(f"{model}: derived ReceiptFor from Run.verified (proof regression only)", flush=True)


if __name__ == "__main__":
    installation, captures = (Path(arg).resolve(strict=True) for arg in sys.argv[1:])
    checker = installation / "checker"
    subprocess.run([sys.executable, "-IB", HERE.parent / "deadlock/refusals.py", installation],
                   check=True)
    corruptions(checker, captures)
    with TemporaryDirectory() as tmp:
        receipts(checker, captures, Path(tmp))
