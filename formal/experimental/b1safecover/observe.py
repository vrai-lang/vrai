"""Ordinary one-worker VM observation for the B1 cover test. No strict packet."""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "b1feas"))
from capture import ENV


def observe(install: Path, out: Path) -> None:
    work = out / "buffer"
    root = work / "root"
    root.mkdir(parents=True)
    entry = "buffer.spock"
    source = (HERE / entry).read_text()
    (root / entry).write_text(source)
    graph = subprocess.run([install / "surface_ast_dump", "--inventory", entry],
                           cwd=root, check=True, timeout=15, capture_output=True)
    (work / "graph.json").write_bytes(graph.stdout)

    # Run the engine once. Retain its completed frontier order and tagged
    # values without reconstructing states from public output or edges.
    vm = subprocess.run([install / "spock", "check", entry, "--root", ".", "--model", "buffer",
                         "--workers", "1", "--local", "--no-config", "--no-cache", "--no-gpu",
                         "--ignore-expect", "--json"], env=dict(ENV, VRAI_CAPTURE="buffer"),
                        cwd=root, timeout=15, text=True, capture_output=True)
    (work / "vm.log").write_text(vm.stderr)
    (work / "result.json").write_text(vm.stdout)
    vm.check_returncode()
    events = []
    for line in vm.stderr.splitlines():
        if line.startswith("#273 "):
            _, key, raw = line.split(" ", 2)
            if (key, raw) != ("edges", "[]"):
                events.append((key, json.loads(raw)))
    keys = [key for key, _ in events]
    if keys != ["input", "execution", "row", "row", "row", "result", "ir"]:
        raise ValueError(f"unexpected VM events {keys}")
    original, executed, *rows, result, ir = (data for _, data in events)
    if original != {"entry": entry, "source": source, "root": ".", "model": "buffer"}:
        raise ValueError("unexpected VM input")
    if (executed["program"] != ir or executed["backend"] != "Vm" or not executed["check"]
            or executed["workers"] != 1 or executed["coi"] or executed["por"]
            or executed["run"] != "buffer" or result["run"] != "buffer"
            or result["cached"] or result["continuation"] or result["model"] != "buffer"
            or result["files"] != ir["files"] or ir["files"] != [entry]):
        raise ValueError("expected one fresh buffer execution")
    public = json.loads(vm.stdout)
    report = result["report"]
    if (public["outcome"] != {"kind": "ok"} or public["trace"] or report["outcome"] != "Ok"
            or report["unchecked"] or public["unchecked"] or report["search"]["seen"] != "plain"
            or public["model"] != "buffer" or public["distinct"] != len(rows)
            or report["distinct"] != len(rows) or not ir["model"]["deadlock"]):
        raise ValueError("wrong outcome, policy or cover count")
    (work / "ir.json").write_text(json.dumps(ir))
    (work / "cover.json").write_text(json.dumps({"cover": rows}))
    (work / "settings.json").write_text(json.dumps(result["settings"]))
    print("VM exit", vm.returncode, "distinct", public["distinct"], "generated", public["generated"])


if __name__ == "__main__":
    observe(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
