"""Read the experimental Rust observations. Re-export and lower, never search."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys


HERE = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(HERE / "stage_effects.py"))
DEPTHS = [1, 5, 15, 35, 70, 122, 190, 270, 355, 435, 503, 555, 590, 610, 620, 624, 625]


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def unique(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate JSON member")
    return obj


def decode(data: bytes):
    return json.loads(data, object_pairs_hook=unique, parse_constant=invalid)


def invalid(value: str):
    raise ValueError(f"invalid JSON number: {value}")


def same(label: str, actual: object, expected: object) -> None:
    # Keep JSON true, 1 and 1.0 distinct.
    if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError(f"unexpected {label}")


def event(line: bytes, tag: str) -> bytes:
    prefix = f"#273 {tag} ".encode()
    if not line.startswith(prefix) or not line.endswith(b"\n"):
        raise ValueError(f"expected complete {tag} event")
    return line[len(prefix):-1]


def inventory(spock: Path, exporter: Path, raw: Path, out: Path, stem: str, name: str) -> str:
    entry = f"examples/effects/{stem}.spock"
    source = STAGE["pinned"](f"spock/{entry}")
    directory = raw / stem
    if (directory / entry).read_bytes() != source:
        raise ValueError("source differs from effects pilot")
    original = (directory / "events.log").read_bytes()
    public = (directory / "stdout.json").read_bytes()
    log = decode((directory / "run.json").read_bytes())
    nonce = log["env"]["VRAI_CAPTURE"]
    if not re.fullmatch("[a-f0-9]{64}", nonce):
        raise ValueError("malformed invocation id")
    env = {"VRAI_CAPTURE": nonce, "SPOCK_VM": "1", "SPOCK_PACK": "0",
           "SPOCK_SROA": "0", "SPOCK_FLAT": "0"}
    args = ["check", entry, "--root", ".", "--model", "m", "--workers", "1",
            "--local", "--no-config", "--no-cache", "--no-gpu", "--ignore-expect", "--json"]
    same("observation", log, {"spock": digest(spock.read_bytes()), "source": digest(source),
         "args": args, "env": env, "exit": 0, "stdout": digest(public), "events": digest(original)})
    edge, again, inp, exe, *rows, result, ir = original.splitlines(keepends=True)
    same("imports", [decode(event(x, "edges")) for x in (edge, again)], [[], []])
    same("input", decode(event(inp, "input")),
         {"entry": entry, "model": "m", "root": ".", "source": source.decode()})
    ir_bytes = event(ir, "ir")
    program = decode(ir_bytes)
    settings = {"backend": "Vm", "workers": 1, "progress": False, "coi": False, "por": False,
                "max_distinct": None, "expected_distinct": None, "max_memory_bytes": None}
    same("execution", decode(event(exe, "execution")), {
        "run": nonce, "program": program, "total_actions": list(range(6)), "check": True, **settings})
    observed = decode(event(result, "result"))
    elapsed = observed["report"]["elapsed"]
    counts = {"depth": len(DEPTHS), "distinct": DEPTHS[-1], "generated": 3751,
              "distinct_by_depth": DEPTHS, "unchecked": []}
    same("engine result", observed, {
        "run": nonce, "model": "m", "files": [entry], "cached": False,
        "settings": {**settings, "cache": False, "gpu": False},
        "report": {**counts, "elapsed": elapsed, "outcome": "Ok", "witnesses": [],
                   "search": {"seen": "plain", "distinct_by_depth": DEPTHS}}})
    same("public result", decode(public), {
        **counts, "version": 1, "model": "m", "spec": entry, "outcome": {"kind": "ok"},
        "seen_set": "plain", "trace": [], "expected": "ok", "expectation_matched": True,
        "passed": True, "warnings": [], "seconds": elapsed["secs"] + elapsed["nanos"] / 1e9})
    values = [decode(event(line, "row")) for line in rows]
    if len(values) != DEPTHS[-1] or len({json.dumps(x, sort_keys=True) for x in values}) != len(values):
        raise ValueError("partial or repeated frontier")

    # A fresh, single-file snapshot. --ir-json exits before engine construction.
    dest = out / stem
    (dest / entry).parent.mkdir(parents=True)
    (dest / entry).write_bytes(source)
    subprocess.run([spock, "check", entry, "--local", "--no-config", "--root", ".",
                    "--model", "m", "--ir-json", "lowered.json"], env={}, cwd=dest, check=True)
    if (dest / "lowered.json").read_bytes() != ir_bytes:
        raise ValueError("executed IR differs from fresh lowering")
    export = subprocess.run([exporter, "--inventory", entry], env=env, cwd=dest,
                            capture_output=True, check=True)
    first, second, bindings = export.stderr.splitlines(keepends=True)
    same("export imports", [decode(event(x, "edges")) for x in (first, second)], [[], []])
    same("effect bindings", decode(event(bindings, "bindings")),
         ["m", program["consts"], program["types"]])
    graph = decode(export.stdout)
    plain = decode(subprocess.check_output([exporter, entry], env={}, cwd=dest))
    # Capture uses --root . whereas the source fixture uses the file's parent.
    # Compare the complete AST, including spans. Only the module prefix/root differ.
    same("inventory graph", graph, {**plain, "root": ".", "files": [
        {**plain["files"][0], "module": f"examples::effects::{stem}"}],
        "inventory": [{"model": "m", "invariant": [], "step_property": [], "temporal": [],
                       "refinement": [], "fairness": 0}]})
    canonical = json.dumps(plain, sort_keys=True, separators=(",", ":"))
    fixture = f"def {name} : Surface.Graph := source_graph% {json.dumps(canonical)}"
    if fixture not in STAGE["pinned"](f'{STAGE["SEM"]}/SemFixtures.lean').decode().splitlines():
        raise ValueError("source graph differs from pilot")
    # Preserve the observed order and original tagged JSON. No sorting or deduplication.
    packet = (b'{"program":' + ir_bytes + b',"cover":[' +
              b",".join(event(x, "row") for x in rows) + b']}')
    (out / f"{stem}.json").write_bytes(packet)
    print(stem, "ir", digest(ir_bytes), "graph", digest(canonical.encode()), "rows", len(values),
          digest(b"".join(rows)), "packet", digest(packet))
    return nonce


def main(spock: Path, exporter: Path, raw: Path, out: Path) -> None:
    if not all(p.is_absolute() for p in (spock, exporter, raw, out)):
        raise ValueError("use absolute paths")
    out.mkdir(mode=0o700)
    runs = [inventory(spock, exporter, raw, out, stem, name)
            for stem, name in [("two_counters", "twoCounters"), ("init_order", "initOrder")]]
    if runs[0] == runs[1]:
        raise ValueError("repeated invocation id")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
