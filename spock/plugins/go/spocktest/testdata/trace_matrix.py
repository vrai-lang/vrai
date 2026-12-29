"""Build subprocess fixtures for the four typed RFD0008 readers."""

import json
import os
import shlex
import subprocess
import sys
from copy import deepcopy
from pathlib import Path

GOLDEN = Path(__file__).resolve().parents[4] / "crates/spock/tests/golden/trace"
EXITS = {"matches": 0, "invariant": 12, "step_property": 13, "diverges": 14,
         "coverage": 16, "gate_failed": 16, "error": 150}
STATUSES = (0, 2, 12, 13, 14, 16, 17, 18, 20, 150, 99)
GATE = "actions covered 1/3: missing State::jump, State::drift"


def golden(kind: str, version: int) -> dict:
    name = "gate_failed" if kind == "coverage" else kind
    doc = json.loads((GOLDEN / f"{name}.json").read_text())
    doc["version"] = version
    if version < 3:
        doc.pop("unchecked")
        doc["outcome"].pop("outside_bounds", None)
    if version == 1:
        doc.pop("mode")
        doc.pop("search")
    doc["outcome"]["kind"] = kind
    if EXITS[kind] == 16:
        doc["outcome"]["errors"] = ["first", "second"]
    return doc


def fixtures(version: int):
    """Yield name, raw stdout, exit status and expected public kind."""
    for kind, status in EXITS.items():
        doc = golden(kind, version)
        normalized = "coverage" if status == 16 else kind
        yield kind, json.dumps(doc | {"extra": 42}), status, normalized
        for other in STATUSES:
            if other != status:
                yield f"{kind}-exit-{other}", json.dumps(doc), other, "reject"
        if kind != "error":
            del doc["model"]
            yield f"{kind}-missing-model", json.dumps(doc), status, "reject"
            yield f"{kind}-wrong-model", json.dumps(doc | {"model": "other"}), status, "reject"

    match = golden("matches", version)
    raw = json.dumps(match)
    for name, text in [("empty", ""), ("invalid", "{bad}"), ("truncated", raw[:-1]),
                       ("second", raw + "{}"), ("closing", raw + "]"), ("array", "[]"),
                       ("unquoted", raw.replace('"matches"', 'matches'))]:
        yield name, text, 0, "reject"
    del match["outcome"]
    yield "missing-outcome", json.dumps(match), 0, "reject"
    for i, out in enumerate([None, [], 1, {}, *({"kind": k} for k in
                             [None, 1, [], ["matches"], "bogus", "skipped"])]):
        yield f"outcome-{i}", json.dumps(match | {"outcome": out}), 0, "reject"

    for kind, field in [("error", "message"), ("coverage", "errors"), ("gate_failed", "errors")]:
        doc = golden(kind, version)
        del doc["outcome"][field]
        yield f"{kind}-missing-{field}", json.dumps(doc), EXITS[kind], "reject"
        values = [None, 1] if kind == "error" else [None, [], "bad", ["a", 1], ["a", None]]
        for i, value in enumerate(values):
            doc["outcome"][field] = value
            yield f"{kind}-{field}-{i}", json.dumps(doc), EXITS[kind], "reject"

    error = golden("error", version)
    yield "null-model", json.dumps(error | {"model": None}), 150, "error"
    for status in (150, 20):
        yield f"missing-kind-{status}", json.dumps(error | {"outcome": {"message": "bad"}}), status, "reject"
    for i, cause in enumerate([True, 123, [], {}]):
        error["outcome"]["cause"] = cause
        yield f"cause-150-{i}", json.dumps(error), 150, "reject"
    error["outcome"]["cause"] = "budget"
    for status in (20, 150, 2, 0):
        yield f"budget-{status}", json.dumps(error), status, "reject"
    del error["outcome"]["message"]
    yield "missing-message-20", json.dumps(error), 20, "reject"
    for i, cause in enumerate([None, "unknown", 5]):
        doc = golden("error", version)
        doc["outcome"]["cause"] = cause
        yield f"cause-{i}", json.dumps(doc), 20, "reject"
    match["outcome"] = {"kind": "matches", "cause": "budget"}
    yield "misplaced-budget", json.dumps(match), 0, "reject"

    sampled = golden("diverges", version)
    out = sampled["outcome"]
    out["states"] = 4
    out["misses"] = [deepcopy(out["misses"][0]) for _ in range(3)]
    out["misses"][0]["why"].update(candidates=2, allowed=[1, 3])
    yield "sample", json.dumps(sampled), 14, "diverges"


def invalid_versions():
    doc = golden("matches", 1)
    del doc["version"]
    yield "missing-version", json.dumps(doc)
    # Insert the actual token so 1e0 and 1.0 stay distinct.
    for token in ('null', 'true', 'false', '"1"', '"2"', '"3"', '0', '-1', '4', '1.5',
                  '2.9', '3.1', '4294967297', '[]', '{}', '1.0', '2.0', '3.0', '1e0'):
        yield f"version-{token}", '{"version":' + token + ',' + json.dumps(doc)[1:]


def generate(folder: Path) -> None:
    rows = []

    def add(name, version, status, kind, text, model="checked", source="matches", gate=False):
        # Live cases forward the adapter's arguments and stdin. Fixtures drain stdin
        # and replay the exact bytes, including empty and malformed documents.
        script = folder / name
        if text is None:
            body = 'exec "$SPOCK_BIN" "$@"'
        else:
            body = f"cat >/dev/null || exit 101\nprintf '%s' {shlex.quote(text)}\nexit {status}"
        script.write_text("#!/bin/sh\n" + body + "\n")
        script.chmod(0o700)
        rows.append(f"{name}\t{version}\t{status}\t{kind}\t{model}\t{source}\t{int(gate)}")

    for version in (1, 2, 3):
        for name, text, status, kind in fixtures(version):
            add(f"v{version}-{name}", version, status, kind, text)
    for name, text in invalid_versions():
        add(name, 0, 0, "reject", text)

    for source, model, status, raw_kind, flags in [
        ("matches", "checked", 0, "matches", []),
        ("invariant", "checked", 12, "invariant", []),
        ("step_property", "checked", 13, "step_property", []),
        ("diverges", "checked", 14, "diverges", []),
        ("diverges", "checked", 14, "diverges", ["--require-all-actions"]),
        ("matches", "checked", 16, "gate_failed", ["--require-all-actions"]),
        ("error", "checked", 150, "error", []),
        ("mapping_error", "mapped", 17, "mapping_error", []),
        ("strict", "m", 18, "inconclusive", ["--strict"]),
    ]:
        stdin = (GOLDEN / f"{source}.jsonl").read_bytes()
        result = subprocess.run([os.environ["SPOCK_BIN"], "trace", str(GOLDEN / "golden.spock"),
                                 "-", "--model", model, "--no-daemon", "--json", *flags],
                                input=stdin, stdout=subprocess.PIPE)
        doc = json.loads(result.stdout)
        if (result.returncode, doc["version"], doc["outcome"]["kind"]) != (status, 3, raw_kind):
            raise ValueError((source, result.returncode, doc))
        if status == 16 and doc["outcome"]["errors"] != [GATE]:
            raise ValueError(doc)
        gate = "--require-all-actions" in flags
        name = f"live-{source}" + ("-gate" if gate else "")
        (folder / f"{name}.json").write_bytes(result.stdout)
        kind = "coverage" if status == 16 else raw_kind
        if status in (17, 18):
            add(name, 3, status, "reject", result.stdout.decode(), model, source)
        else:
            add(name, 3, status, kind, None, model, source, gate)
    (folder / "cases.tsv").write_text("\n".join(rows) + "\n")
    print(f"{len(rows) - 9} fixture cases and 9 live CLI cases per reader", flush=True)


if __name__ == "__main__":
    generate(Path(sys.argv[1]))
