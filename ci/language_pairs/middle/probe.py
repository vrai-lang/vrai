"""Run the paired diagnostics independently of the frozen matrix."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from cases import BIN, FLAGS
from inventory import require
from receipt_checks import composed_invariant, refinement
from run import collect
from validate import check_target, observation

HERE = Path("ci/language_pairs/middle")


def pairs() -> dict[str, tuple[str, str]]:
    rows = {}
    for line in (HERE / "pairs.tsv").read_text().splitlines():
        key, stem, name = line.split("\t")
        require(key not in rows, key)
        rows[key] = (str(HERE / f"{stem}.spock"), name)
    return rows


def atom_refusal(entry: str, model: str) -> None:
    # The matrix collector stops at lowering errors. Show both CLIs here.
    command = [BIN, "check", entry, "--model", model]
    stock = subprocess.run(command + ["--json", "--no-cache"], text=True, capture_output=True)
    answer = subprocess.run(command + FLAGS, text=True, capture_output=True)
    outcome = json.loads(stock.stdout)["outcome"]
    result = json.loads(answer.stdout)["result"]
    message = "Color::red isn't a constructor of `Color`"
    require(stock.returncode == 150 and outcome["kind"] == "error" and outcome["message"] == message, outcome)
    require(answer.returncode == 15 and result["status"] == "unverified"
            and result["reason"] == f"engine refused: {message}", result)
    print(model, result["reason"], flush=True)


def compare(key: str, entry: str, name: str, broken: bool, case: dict) -> None:
    model = name + ("_bad" if broken else "_ok")
    code, stock = case["stock"]
    violation = {"kind": "invariant", "name": f"State::{name}"}
    failure = {"predicateFalse": {"slot": 0}}
    if key == "ModelEntry.Refines":
        violation = {"kind": "step_property", "name": "refines unit via State::image"}
        failure = {"refinementStep": {"position": 2, "index": 0}}
    elif key == "expect.deadlock":
        violation = {"kind": "deadlock"}
        failure = "deadlock"
    require(stock["outcome"] == (violation if broken else {"kind": "ok"}) and not stock["unchecked"], stock)
    # Ordinary Spock grades expect separately from the outcome.
    expected_exit = int(not broken) if key == "expect.deadlock" else int(broken)
    require(code == expected_exit, (model, code))
    trace = [step["state"]["n"] for step in stock["trace"]]
    require(trace == ([0, 2] if broken else []), (model, trace))

    result = case["answer"][1]["result"]
    if key == "try-in-expression":
        require(result["status"] == "unverified" and
                result["reason"].startswith("unsupported source: gap: expression at 122"), result)
        observation(case, entry, model)
        print(model, result["reason"], flush=True)
        return
    positive = "verified-projected" if key == "expect.deadlock" else "verified-full"
    require(result["status"] == ("refuted" if broken else positive), result)
    require(result.get("failure") == (failure if broken else None), result)
    require("engine_comparison" not in result, result)
    if broken:
        require(result["states"] == len(trace), result)
    omitted = [["expect", 3]] if key == "expect.deadlock" else []
    scope = dict(constraints=[], omitted=omitted, pending=[]) if broken or omitted else {}
    require(result.get("scope", {}) == scope, result)

    try:
        if key == "ModelEntry.Refines":
            target = dict(position=2, index=0, spec=["unit"], map=["State", "image"], standing="selected", open=False)
            refinement(case, entry, model, target, failure if broken else None)
            return
        if key == "ModelEntry.Type":
            expected = dict(handlers=[dict(position=0, effect="Limit", handler="Two" if broken else "One")])
            if broken:
                # The child overrides the type binding. Init, next and the invariant stay in the parent.
                owners = [model, *([name + "_ok"] * 3)]
                expected["imports"] = dict(items=[dict(file=entry, index=i) for i in range(9)], copies=[],
                                           origins=[dict(entry=dict(file=entry, model=owner, position=i))
                                                    for i, owner in enumerate(owners)])
            composed_invariant(case, entry, model, broken, expected)
            return
        if key in {"method.seq.all", "method.seq.any", "method.seq.fold", "method.seq.map"}:
            generated = ["Fn?0", "apply?0"]
            if key == "method.seq.fold":
                generated.append("fold?0")
            expected = dict(generics=dict(copies=[], idle=[], generated=generated))
            composed_invariant(case, entry, model, broken, expected)
            return
        observation(case, entry, model)
        if violation["kind"] == "invariant":
            check_target(result, "invariant", name, 2, broken)
    except (AssertionError, ValueError) as error:
        routes = [a["route"] for a in case["attempts"]]
        detail = str(error) or str(result)
        raise ValueError(f"receipt rejected ({routes}): {detail}") from error


def main(ids: list[str]) -> None:
    rows = pairs()
    require(set(ids) <= rows.keys() and len(ids) == len(set(ids)), "unknown or duplicate ID")
    errors = []
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "attempts.jsonl"
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        for key in ids or rows:
            entry, name = rows[key]
            for suffix in ("_ok", "_bad"):
                model = name + suffix
                try:
                    if key == "Pattern.Atom":
                        atom_refusal(entry, model)
                    else:
                        compare(key, entry, name, suffix == "_bad", collect(entry, model, log))
                except (AssertionError, ValueError) as error:
                    errors.append(f"{key} {model}: {error}")
    if errors:
        raise SystemExit("\n".join(errors))


if __name__ == "__main__":
    main(sys.argv[1:])
