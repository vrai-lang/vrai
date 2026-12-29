"""Compare ordinary and audited experimental Seq.map after reached specialization."""
from copy import deepcopy
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import run
from inventory import require
from smoke import PROFILE


SOURCE = Path(__file__).resolve().relative_to(Path.cwd()).with_name("mixed_map.spock")
DIGEST = "a35803340320b712f7e683281c1a48f9b92d5d7977b1b2817da8b573e0cb1334"
OK, BAD = "mixed_map_ok", "mixed_map_bad"
INITIAL = [dict(action=None, args=[], state=dict(n=0))]
JUMP = INITIAL + [dict(action="State::jump", args=[], state=dict(n=2))]
CLAIM = "ComposeStatementV11.Claim"


def exact(actual: object, expected: object, label: str) -> None:
    # A Boolean must not stand in for a state, slot, exit code or process count.
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True), label)


def check(case: dict, entry: Path, model: str, trace: list) -> str:
    exact(case["command"], [run.BIN, "check", str(entry), "--model", model], "wrong command")
    exact(case["files"], {str(entry): run.digest(entry)}, "wrong source")
    exact(case["lowered"], ["unsupported generic functions", None], "wrong lowering")
    exit_code = 1 if trace else 0
    outcome = dict(kind="invariant", name="State::safe") if trace else dict(kind="ok")
    code, stock = case["stock"]
    exact([code, stock["outcome"], stock["trace"], stock["unchecked"], stock.get("back_to")],
          [exit_code, outcome, trace, [], None], "wrong ordinary result")

    # The sole invariant occupies slot zero. A failure at init uses a whole
    # replay, whereas the jump requires a span covering the transition.
    status = "refuted" if trace else "verified-full"
    request = case["answer"][1]["result"]["receipt"]["request"]
    require(re.fullmatch("[0-9a-f]{64}", request) and request != "0" * 64, "invalid request")
    result = dict(status=status, engine="finite", semantics="v1.1",
                  receipt=dict(statement=CLAIM, request=request),
                  generics=dict(copies=[dict(function="identity", name="identity<Int>")], idle=[]))
    if trace:
        result.update(states=len(trace), failure=dict(predicateFalse=dict(slot=0)),
                      scope=dict(omitted=[], constraints=[], pending=[]))
    exact(case["answer"], [exit_code, dict(model=model, profile=PROFILE, experimental=True,
                                           unsigned=True, result=result)], "wrong experimental result")
    attempts = case["attempts"]
    require(attempts and all(a["model"] == model and a["request"] == request
                             and a["status"] == "unverified" for a in attempts[:-1]), "wrong attempts")
    exact(attempts[-1], dict(model=model, request=request, status=status, statement=CLAIM,
                             route="spansC" if len(trace) == 2 else "whole", reason="-",
                             replay=1, audit=1), "wrong final audit")
    return request


def challenge(case: dict, entry: Path, model: str, trace: list) -> None:
    def rejected(changed: dict, reason: str, label: str) -> None:
        try:
            check(changed, entry, model, trace)
        except ValueError as error:
            require(str(error) == reason, f"{label}: unexpected rejection {error}")
            print(entry.name, model, "rejected", label)
        else:
            raise ValueError(f"{model}: accepted {label}")

    changed = deepcopy(case)
    changed["answer"][1]["result"]["generics"]["copies"].clear()
    rejected(changed, "wrong experimental result", "missing identity copy")
    changed = deepcopy(case)
    changed["attempts"][-1]["audit"] = 0
    rejected(changed, "wrong final audit", "missing audit")
    changed = deepcopy(case)
    changed["attempts"][-1]["request"] = "1" * 64
    rejected(changed, "wrong final audit", "foreign request")
    if trace:
        changed = deepcopy(case)
        changed["answer"][1]["result"]["states"] = 3 - len(trace)
        rejected(changed, "wrong experimental result", "swapped initial and jump lengths")
        changed = deepcopy(case)
        changed["stock"][1]["trace"][-1]["state"]["n"] = 1
        rejected(changed, "wrong ordinary result", "changed witness")
        changed = deepcopy(case)
        changed["answer"][1]["result"]["failure"]["predicateFalse"]["slot"] = False
        rejected(changed, "wrong experimental result", "Boolean slot")


def mutate(source: str, entry: Path, old: str, new: str) -> Path:
    require(source.count(old) == 1, f"{entry}: ambiguous edit")
    entry.write_text(source.replace(old, new))
    return entry


def refusals(source: str, directory: Path, build: Path, lean: str) -> None:
    # Send the parsed graph to Lean independently of Rust lowering. Seq.map
    # can return Bool, but that sequence cannot equal the Int sequence here.
    runner = directory / "Run.lean"
    runner.write_text("import V11SpecializeSearch\ndef main := F0.V11.Search.mainG\n")
    for name, old, new, reason in [
        ("owner", "State::increment", "Missing::increment",
         r"refused\tsafe: Missing::increment is no function"),
        ("output", "fn increment(x: Int) -> Int { x + 1 }", "fn increment(x: Int) -> Bool { x > 0 }",
         r"unread\tgap: (?:type mismatch|operand types) at \d+"),
    ]:
        entry = mutate(source, directory / f"{name}.spock", old, new)
        code, graph = run.invoke([run.DUMPS[1], str(entry)])
        print(name, run.digest(entry), code, graph.get("lowered", graph))
        require(code == 0 and graph["entry"] == str(entry)
                and isinstance(graph["lowered"][OK], str) and graph["lowered"][OK],
                f"{name}: expected Rust rejection after parsing")
        path, cert = entry.with_suffix(".json"), entry.with_suffix(".cert")
        path.write_text(json.dumps(graph))
        proc = subprocess.run([lean, "-j1", "--run", runner, path, OK, "700", cert],
                              env=dict(os.environ, LEAN_PATH=str(build / "lib")),
                              capture_output=True, text=True, timeout=600)
        print(name, proc.returncode, repr(proc.stdout), repr(proc.stderr), "certificate", cert.exists())
        require(proc.returncode == 1 and re.fullmatch(reason + "\n", proc.stdout)
                and not proc.stderr and not cert.exists(), f"{name}: wrong Lean refusal")


def main() -> None:
    build, lean = sys.argv[1:]
    print("SHA-256", {tool: run.digest(tool) for tool in (lean, run.BIN, *run.DUMPS)})
    require(run.digest(SOURCE) == DIGEST, "changed map fixture")
    source = SOURCE.read_text()
    with tempfile.TemporaryDirectory(dir="spock/target") as tmp:
        directory = Path(tmp).resolve().relative_to(Path.cwd())
        free = mutate(source, directory / "free.spock", "State::increment", "increment")
        log = directory.resolve() / "attempts.jsonl"
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        requests = set()
        for entry, model, trace in [(SOURCE, OK, []), (SOURCE, BAD, JUMP), (free, OK, INITIAL)]:
            log.write_text("")
            try:
                case = run.collect(str(entry), model, log)
            finally:
                print(log.read_text(), end="")
            print(json.dumps(case, sort_keys=True))
            requests.add(check(case, entry, model, trace))
            challenge(case, entry, model, trace)
        require(len(requests) == 3, "expected three distinct audited requests")
        refusals(source, directory, Path(build), lean)
        print("Qualified toggle verified, jump refuted at 0 -> 2, free refuted at 0, both invalid maps refused")


if __name__ == "__main__":
    main()
