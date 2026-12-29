"""Run the paired diagnostics independently of the frozen matrix."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from cases import BIN, FLAGS
from inventory import require
from receipt_checks import composed_invariant, deadlock, exact, invariant, refinement
from run import collect
from validate import CORPUS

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
    if key == "ModelEntry.Refines":
        violation = {"kind": "step_property", "name": "refines unit via State::image"}
    elif key == "expect.deadlock":
        violation = {"kind": "deadlock"}
    require(stock["outcome"] == (violation if broken else {"kind": "ok"}) and not stock["unchecked"], stock)
    # Ordinary Spock grades expect separately from the outcome.
    expected_exit = int(not broken) if key == "expect.deadlock" else int(broken)
    require(type(code) is int and code == expected_exit, (model, code))
    action = {
        "ModelEntry.Atoms": "State::size",
        "ModelEntry.Type": "State::next",
        "expect.deadlock": "State::stop",
    }.get(key, "State::jump")
    # The inherited binding is already present at init and survives next.
    fields = {"limit": {"n": 2}} if key == "ModelEntry.Type" else {}
    expected_trace = [
        dict(action=None, args=[], state=dict(n=0, **fields)),
        dict(action=action, args=[], state=dict(n=2, **fields)),
    ] if broken else []
    exact(stock.get("trace"), expected_trace, "wrong ordinary trace")
    require("back_to" not in stock, "wrong ordinary trace: unexpected loop")

    require(case["answer"][1]["result"]["status"] != "unverified", "missing paired verdict")
    try:
        if key == "expect.deadlock":
            deadlock(case, entry, model, broken, position=3)
            return
        if key == "ModelEntry.Refines":
            target = dict(position=2, index=0, spec=["unit"], map=["State", "image"], standing="selected", open=False)
            failure = {"refinementStep": {"position": 2, "index": 0}} if broken else None
            refinement(case, entry, model, target, failure)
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
        if key == "method.seq.fold":
            expected = dict(generics=dict(copies=[], idle=[], generated=["Fn?0", "apply?0", "fold?0"]))
            composed_invariant(case, entry, model, broken, expected)
            return
        invariant(case, entry, model, name, broken)
    except (AssertionError, ValueError) as error:
        routes = [a["route"] for a in case["attempts"]]
        detail = str(error) or str(case["answer"][1]["result"])
        raise ValueError(f"receipt rejected ({routes}): {detail}") from error


def main(ids: list[str]) -> None:
    rows = pairs()
    require(set(ids) <= rows.keys() and len(ids) == len(set(ids)), "unknown or duplicate ID")

    # Keep cold-cache linker warnings out of the first model's stderr.
    checker = CORPUS["check"]
    lean = checker.compiler()
    lib = checker.library(lean)
    for name in checker.DISCOVERY:
        checker.writer(lean, lib, name)

    errors = []
    requests = {}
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
                        case = collect(entry, model, log)
                        compare(key, entry, name, suffix == "_bad", case)
                        request = case["answer"][1]["result"]["receipt"]["request"]
                        owner = requests.setdefault(request, (entry, model))
                        require(owner == (entry, model), f"reused request from {owner}")
                except (AssertionError, ValueError) as error:
                    errors.append(f"{key} {model}: {error}")
    if errors:
        raise SystemExit("\n".join(errors))


if __name__ == "__main__":
    main(sys.argv[1:])
