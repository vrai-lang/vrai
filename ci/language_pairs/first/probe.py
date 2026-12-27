"""Run diagnostic pairs without changing the registered matrix or its snapshot."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from cases import BIN, DUMPS, FLAGS, HERE
from inventory import require
from run import invoke
from validate import CORPUS

ROOT = Path("ci/language_pairs/first")


# Expectations only. No ID, expected outcome or per-case options go to either CLI.
REFUSED = {
    "deadline": "the engine doesn't check branching properties with model fairness",
    "history": "cannot check pure-past safety",
    "symmetric": "the engine doesn't check liveness under symmetry",
    "field": "this command does not check covers goals",
    "keyed": "this command does not check covers goals",
    "ladder": "this command does not check covers goals",
    "guard_match": "unsupported action match guards",
    "pattern": "unsupported predicate patterns",
    "hole": "`_` isn't a value",
    "no_else": "an `if` that has a value needs an `else`",
}
OPEN = {
    "handler": "a step changes self, and init does not",
    "trait_call": "gap: declaration",
    "function_const": "gap: type",
    "generic_method": "gap: expression",
    "generic_record": "gap: expression",
    "generic_sum": "gap: type",
    "law": "F0.Models.Error.unknownModel",
}
DUTIES = {
    "branch": ("property", "State::soon", {"propertyFalse": {"index": 0, "position": 2}}),
    "bound": ("property", "State::visit", {"propertyFalse": {"index": 0, "position": 3}}),
    "admitted": ("property", "State::safe", {"propertyFalse": {"index": 0, "position": 3}}),
    "fair_ref": ("property", "refines target::goal via State::view: fairness",
                 {"fairnessFalse": {"clause": 0, "index": 0, "position": 2}}),
    "limited_ref": ("step_property", "refines limit::goal via State::project",
                    {"refinementStep": {"index": 0, "position": 3}}),
    "law": ("invariant", "Laws::Join_idem_Bool", None),
}


def entries() -> dict[str, Path]:
    sources = {}
    for path in ROOT.glob("*.spock"):
        line = path.read_text().splitlines()[0]
        if line.startswith("// "):
            key = line[3:]
            require(key not in sources, f"duplicate ID {key}")
            sources[key] = path
    ordered = {}
    for line in (HERE / "catalog.tsv").read_text().splitlines():
        area, key, _, _ = line.split("\t")
        if area != "Excluded" and key in sources:
            ordered[key] = sources[key]
    require(len(ordered) == 45 and ordered.keys() == sources.keys(), "missing or unknown pair")
    return ordered


def check(path: Path, model: str, broken: bool, log: Path) -> dict:
    command = [BIN, "check", str(path), "--model", model]
    stem = path.stem
    # Ordinary lowering errors also write a diagnostic to stderr.
    proc = subprocess.run(command + ["--json", "--no-cache"], capture_output=True, text=True)
    code, stock = proc.returncode, json.loads(proc.stdout)
    log.write_text("")
    exit_code, record = invoke(command + FLAGS)
    result = record["result"]
    outcome = stock["outcome"]
    status = result["status"]
    print(model, code, outcome, exit_code, status, result.get("reason", ""),
          result.get("failure", ""), result.get("scope", ""), flush=True)
    require(record["model"] == model and exit_code == CORPUS["EXIT"][status], model)
    if status != "unverified":
        receipt = result["receipt"]
        attempts = [json.loads(line) for line in log.read_text().splitlines()]
        require(any(a["model"] == model and a["request"] == receipt["request"]
                    and a["statement"] == receipt["statement"] and a["status"] == status
                    and a["audit"]["processes"] > 0 and a["replay"]["processes"] > 0
                    for a in attempts), f"{model}: no matching replay and audit")
    if stem in REFUSED:
        require(code == 150 and outcome["kind"] == "error" and REFUSED[stem] in outcome["message"]
                and status == "unverified" and REFUSED[stem] in result["reason"], model)
        return result
    kind, name, failure = DUTIES.get(stem, ("invariant", "State::safe", {"predicateFalse": {"slot": 0}}))
    expected = {"kind": kind, "name": name} if broken else {"kind": "ok"}
    require(code == int(broken) and not proc.stderr and stock["outcome"] == expected
            and not stock["unchecked"] and bool(stock["trace"]) == broken, model)
    if stem in OPEN:
        require(status == "unverified" and OPEN[stem] in result["reason"], model)
        return result
    constrained = stem in ("admitted", "limited_ref")
    full = "verified-full-constrained" if constrained else "verified-full"
    require(status == ("refuted" if broken else full) and "engine_comparison" not in result, model)
    require(result.get("failure") == (failure if broken else None), model)
    if constrained or broken:
        require(result["scope"] == dict(constraints=[["constraints", 2]] if constrained else [],
                                        omitted=[], pending=[]), model)
    return result


def trace_control(model: str, broken: bool) -> None:
    # Holes and component paths are syntax of trace observations.
    code, record = invoke([BIN, "trace", str(ROOT / "component.spock"),
                           str(ROOT / f"{model}.trace"), "--model", "component_ok", "--json"])
    outcome = record["outcome"]
    if broken:
        require(code == 14 and outcome["kind"] == "diverges" and outcome["line"] == 2, outcome)
    else:
        require(code == 0 and outcome["kind"] == "matches" and record["matched"] == 2, record)
    print(model, "trace", outcome["kind"], flush=True)


def main(ids: list[str]) -> None:
    pairs = entries()
    require(len(set(ids)) == len(ids) and set(ids) <= pairs.keys(), "unknown or repeated ID")
    rejected = []
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "attempts.jsonl"
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        for key in ids or pairs:
            path = pairs[key]
            for dump in DUMPS:
                _, graph = invoke([dump, str(path)])
                print(key, dump, graph.get("error") or graph["lowered"], flush=True)
            for suffix in ("_ok", "_bad"):
                model = path.stem + suffix + ("_laws" if key == "pure-trait-law" else "")
                if key in ("ExprKind.Hole", "PathStep.Component"):
                    trace_control(model, suffix == "_bad")
                result = check(path, model, suffix == "_bad", log)
                try:
                    CORPUS["shaped"](result)
                except AssertionError as exc:
                    print(model, "JUDGE REJECTED", str(exc)[:150], flush=True)
                    rejected.append(model)
    require(not rejected, f"judge rejected {rejected}")


if __name__ == "__main__":
    main(sys.argv[1:])
