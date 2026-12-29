"""Live paired experimental grades. No matrix registration or coverage credit."""
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import uuid

import grades
from cases import BIN, DUMPS, FLAGS
from expansion import files
from grade_evidence import ORDINARY, PAIRS, invalid_number, selected_audit, unique, validate_packet
from inventory import require
from run import digest, invoke


def tool_digests() -> dict[str, str]:
    lean = subprocess.check_output(["elan", "which", "lean"], cwd="formal/Surface", text=True).strip()
    return {tool: digest(tool) for tool in [BIN, *DUMPS]} | {"lean": digest(lean)}


def source_files(entry: str) -> dict[str, str]:
    hashes = {path: digest(path) for path in files(entry)}
    for tool in DUMPS:
        code, graph = invoke([tool, entry])
        require(code == 0 and graph["entry"] == entry
                and sorted(f["path"] for f in graph["files"]) == sorted(hashes),
                f"{entry}: wrong source graph")
        for stem, (source, _, _) in PAIRS.items():
            if str(source) == entry:
                for suffix in ("ok", "bad"):
                    model = f"{stem}_{suffix}"
                    require(graph["lowered"][model] is None, f"{model}: lowering failed")
    return hashes


def measured(row: dict, *keys: str) -> None:
    # The CLI reports elapsed time and resource costs as floats. Keep those
    # measurements as decimal text. Evidence numbers must remain JSON integers.
    for key in keys:
        value = row.get(key)
        if type(value) is float:
            require(math.isfinite(value) and value >= 0, f"invalid {key}")
            row[key] = str(value)


def attempt(line: str) -> dict:
    row = json.loads(line, object_pairs_hook=unique, parse_constant=invalid_number)
    measured(row, "wall_s", "discovery_cpu_s", "proof_cpu_s")
    for stage in ("proposal", "replay", "audit"):
        if isinstance(row.get(stage), dict):
            measured(row[stage], "cpu_s", "peak_mb")
    return row


def side(source: Path, model: str, log: Path) -> dict:
    # grades.graded returns only the last response. Keep all three actual
    # replies and isolate each cost log without asking for any verdict twice.
    command = [BIN, "check", str(source), "--model", model]
    data = dict(command=command)
    for call, flags in (("ordinary", ORDINARY), ("raw", FLAGS), ("graded", [*FLAGS, grades.GRADE])):
        log.write_text("")
        run = subprocess.run(command + flags, capture_output=True, text=True,
                             env=dict(os.environ, SPOCK_SOURCE_COSTS=str(log)))
        # Like grades.check, accept a JSON reply alongside build diagnostics.
        # Escape multiline stderr so it cannot introduce a second run marker.
        if run.stderr:
            print(model, call, "stderr", repr(run.stderr), file=sys.stderr, flush=True)
        require(run.stdout, (model, call, run.returncode, run.stderr[:500]))
        answer = json.loads(run.stdout, object_pairs_hook=unique, parse_constant=invalid_number)
        data[call], data[call + "_exit"] = answer, run.returncode
        rows = [attempt(line) for line in log.read_text().splitlines()]
        if call == "ordinary":
            require(not rows, f"{model}: unexpected ordinary proof attempt")
            measured(answer, "seconds")
        else:
            data[call + "_attempts"] = rows
    graded = data["graded"]
    require(isinstance(graded.get("test_grade"), dict), f"{model}: missing grade")
    # Preserve the existing graded selection and proof fields for readers.
    data["test_grade"] = graded["test_grade"]
    data["raw_attempt"] = selected_audit("raw", data["raw_attempts"], graded)
    data["attempt"] = selected_audit("graded", data["graded_attempts"], graded)
    return data


def collect(log: Path) -> dict:
    inputs = {entry: source_files(entry) for entry in dict.fromkeys(str(src) for src, _, _ in PAIRS.values())}
    pairs = {}
    for stem, (source, _, _) in PAIRS.items():
        entry = str(source)
        pair = dict(source=entry, sha256=inputs[entry][entry], files=inputs[entry])
        for suffix in ("ok", "bad"):
            model = f"{stem}_{suffix}"
            pair[suffix] = side(source, model, log)
            print(model, "matched" if pair[suffix]["test_grade"]["grade"]["matched"] else "mismatch",
                  file=sys.stderr, flush=True)
        pairs[stem] = pair
    return pairs


def main(revision: str) -> None:
    require(re.fullmatch("[0-9a-f]{40}", revision), "expected a full revision")
    tools = tool_digests()
    run = uuid.uuid4().hex
    print("grade-pairs run", run, file=sys.stderr, flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        pairs = collect(Path(tmp) / "attempts.jsonl")
    packet = dict(diagnostic="grade-pairs", revision=revision, run=run, tools=tools, profiles=DUMPS,
                  ordinary=ORDINARY, flags=FLAGS, grade_flag=grades.GRADE, pairs=pairs)
    text = json.dumps(packet, separators=(",", ":"), allow_nan=False)
    try:
        validate_packet(text, revision, tool_digests())
    except ValueError:
        # Leave stdout empty on failure. Preserve the original witness for diagnosis.
        raw = pairs["property"]["bad"]["raw"]
        if isinstance(raw, dict) and "result" in raw:
            print("property_bad raw result", json.dumps(raw["result"], separators=(",", ":")),
                  file=sys.stderr, flush=True)
        raise
    print(text, flush=True)


if __name__ == "__main__":
    main(sys.argv[1])
