"""Check the experimental kernel's inclusive count limit on the unchanged barrier."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

CLI = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CLI))
from check import digest
from prove_cases import SPECS, need

BINARY = SPECS.parent / "target/gate/spock"
DUMP = BINARY.parent / "examples/surface_ast_dump"
SOURCE = SPECS / "barrier.spock"
LIMIT = 1 << 24
DUTIES = ["fault freedom", "deadlock freedom", "State::barrier_property"]
COUNT_REASON = "a range may have over 16777216 values"


def request_digest(graph: dict, high: int) -> str:
    # Bind even the refusal to the original graph and the full requested interval.
    axis = dict(name="N", low=1, high=high, unset=False)
    request = dict(graph=graph, model="six", axis=axis)
    raw = json.dumps(request, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    return sha256(raw.encode()).hexdigest()


def receipt(row: dict, high: int, expected: str) -> None:
    need(row["request"] == expected and row["backend"] == "kernel" and row["model"] == "six", row)
    need(row["experimental"] is True and row["unsigned"] is True and row["corpus_credit"] is False, row)
    need(row["scope"] == "range" and row["fixed"] == {}, row)
    need(row["varying"] == [dict(name="N", kind="const", domain=f"1..={high}", anchor="6")], row)
    need(row["assumptions"] == row["constraints"] == row["omissions"] == [], row)
    need(row["requested"] == DUTIES and "witness" not in row, row)
    result = row["result"]
    if high == LIMIT:
        need(row["status"] == "proved" and row["proved_scope"] == "range", row)
        need(row["checked"] == DUTIES and row["method"] == "symbolic-preservation", row)
        need(result["witness"] is None and result["detail"] == row["method"], result)
    else:
        need(row["status"] == "incomplete" and row["proved_scope"] is None, row)
        need(row["checked"] == [] and row["method"] == "none", row)
        # The number proposal can contribute a prefix. Its marker is outside both intervals.
        need(set(result) == {"reason"} and result["reason"].endswith(COUNT_REASON), result)


def mutations(row: dict, high: int, expected: str) -> None:
    axis, = row["varying"]
    changes = {
        "clipped endpoint": dict(varying=[dict(axis, domain=f"1..={high - 1}")]),
        "changed anchor": dict(varying=[dict(axis, anchor="5")]),
        "substituted proved_scope": dict(proved_scope="instance" if high == LIMIT else "range"),
        "missing or invented Step": dict(checked=DUTIES[:-1] if high == LIMIT else DUTIES),
        "invented witness": dict(result=dict(row["result"], witness={"trace": [6]})),
    }
    if high > LIMIT:
        changes["timeout"] = dict(result={"reason": "timeout"})
    for label, change in changes.items():
        try:
            receipt(row | change, high, expected)
        except SystemExit:
            continue
        raise SystemExit(f"N=1..={high} accepted {label}")
    print(f"N=1..={high} rejected {len(changes)} changes:", ", ".join(changes))


def main() -> None:
    for path in (BINARY, DUMP, SOURCE):
        print(path.name, "sha256", digest(path))
    before = SOURCE.read_bytes()
    graph = json.loads(subprocess.check_output([DUMP, SOURCE.name], cwd=SPECS))
    need(graph["lowered"]["six"] is None, graph["lowered"])
    graph["lowered"] = {}  # The CLI sends raw syntax without concrete lowering results.
    for high, code in ((LIMIT, 0), (LIMIT + 1, 15)):
        vary = f"N=1..={high}"
        expected = request_digest(graph, high)
        args = [BINARY, "prove", SOURCE.name, "--model", "six", "--backend", "kernel",
                "--local", "--json", "--vary", vary]
        run = subprocess.run(args, cwd=SPECS, stdout=subprocess.PIPE, text=True)
        print(vary, "expected request", expected, "exit", run.returncode, run.stdout.strip())
        need(SOURCE.read_bytes() == before and run.returncode == code, args)
        row = json.loads(run.stdout)
        receipt(row, high, expected)
        mutations(row, high, expected)


if __name__ == "__main__":
    main()
