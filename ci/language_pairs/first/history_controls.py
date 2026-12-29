"""Exercise F0027 history witnesses on the first pairs. No certification or matrix credit."""
from collections.abc import Callable
from copy import deepcopy
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from inventory import require


def invoke(binary: str, *args: str | Path) -> tuple[int, dict]:
    command = [binary, *args, "--json", "--workers", "1"]
    result = subprocess.run(command, stdout=subprocess.PIPE, text=True, timeout=60)
    print(*args, "exit", result.returncode, result.stdout.strip(), flush=True)
    return result.returncode, json.loads(result.stdout)


def exact(actual, expected, label: str) -> None:
    # JSON true is not the integer 1, including inside a saved prefix.
    require(json.dumps(actual, sort_keys=True) == json.dumps(expected, sort_keys=True),
            f"{label}: expected {expected!r}, got {actual!r}")


def check_history(model: str, code: int, report: dict) -> None:
    stem, sibling = model.split("_")
    keyed = stem == "keyed"
    statuses = ["reached" if sibling == "ok" else "unreachable"]
    if stem == "ladder":
        statuses = ["reached", "reached" if sibling == "ok" else "budget_exhausted"]
    exact(code, 20 if model == "ladder_bad" else 0, "history exit")
    exact(report["model"], model, "model")
    exact(report["outcome"], {"kind": "ok"}, "ordinary outcome")
    exact(report["unchecked"], [], "unchecked duties")
    coverage = report["coverage"]
    exact(coverage["unsupported"], [], "unsupported families")
    require(coverage["complete"] is True and coverage["constrained"] is False,
            "expected complete unconstrained model search")
    exact(coverage["history_searches"], len(statuses), "attempted stages")
    history = coverage["history"]
    exact([entry["status"] for entry in history], statuses, "history verdicts")

    prefix = []
    seeds = []
    for index, entry in enumerate(history, 1):
        goal = "Counter::ready" if index == 1 else "Counter::full"
        exact(entry["stage"], index, "stage number")
        exact(entry["goal"], goal, "ordered predicate")
        exact(entry["carrier"], "#counter", "carrier")
        exact(entry["keyed"], keyed, "carrier kind")
        exact(entry["shortest"], index == 1 and entry["status"] == "reached", "shortest hit")
        exact(entry["seeds"], seeds, "previous hit")
        require(type(entry["distinct"]) is int and entry["distinct"] > 0, "unsearched stage")
        require(re.fullmatch("[0-9a-f]{12}", entry["id"]), "invalid case id")
        if entry["status"] != "reached":
            require(not {"key", "trace", "stages"}.intersection(entry), "witness on a miss")
            continue

        key = True if keyed else None
        exact(entry["key"], key, "observed key")
        prefix.append(dict(goal=goal, id=entry["id"], input_index=index, depth=1, key=key))
        exact(entry["stages"], prefix, "history prefix")
        trace = entry["trace"]
        exact([step["state"]["n"] for step in trace], list(range(index + 1)), "trace from init")
        # All three fixtures start at State::init and take only State::next(self).
        exact([(step["action"], step["args"]) for step in trace],
              [(None, [])] + [("State::next", [])] * index, "history actions and arguments")
        if index > 1:
            exact(trace[:-1], history[0]["trace"], "disconnected ladder trace")
        seeds = [trace[-1]]


def expect_rejection(model: str, label: str, validate: Callable[[], object]) -> None:
    try:
        validate()
    except ValueError:
        print(model, "rejected", label)
        return
    raise ValueError(f"{model} accepted {label}")


def discriminate(model: str, code: int, report: dict) -> None:
    """Change one fact in an accepted CLI response and require rejection under -OO."""
    def reject(label: str, changed_code: int, changed_report: dict) -> None:
        expect_rejection(model, label, lambda: check_history(model, changed_code, changed_report))

    reject("wrong exit", 0 if code else 20, report)
    if code == 0:
        reject("boolean exit", False, report)

    def change(label: str, update: Callable[[list[dict]], None]) -> None:
        changed = deepcopy(report)
        update(changed["coverage"]["history"])
        reject(label, code, changed)

    change("boolean stage", lambda h: h[0].update(stage=True))
    if model == "field_ok":
        change("hit labeled miss", lambda h: h[0].update(status="unreachable"))
        change("boolean offset", lambda h: h[0]["stages"][0].update(input_index=True))
        change("named init", lambda h: h[0]["trace"][0].update(action="State::init"))
        change("init argument", lambda h: h[0]["trace"][0].update(args=[1]))
    elif model.endswith("_bad") and model != "ladder_bad":
        change("miss labeled hit", lambda h: h[0].update(status="reached"))
        change("witness on miss", lambda h: h[0].update(key=None))
    elif model == "keyed_ok":
        change("wrong observed key", lambda h: h[0].update(key=False))
        change("wrong prefix key", lambda h: h[0]["stages"][0].update(key=False))
        change("integer key", lambda h: h[0]["stages"][0].update(key=1))
    elif model == "ladder_ok":
        change("shifted prefix", lambda h: h[1]["stages"][0].update(input_index=0))
        change("cumulative depth", lambda h: h[1]["stages"][1].update(depth=2))
    elif model == "ladder_bad":
        change("global miss", lambda h: h[1].update(status="unreachable"))
        change("unsearched second stage", lambda h: h[1].update(distinct=0))
        change("lost first hit", lambda h: h[0].update(status="budget_exhausted"))


def saved_cases(model: str, directory: Path, history: list[dict]) -> list[Path]:
    files = []
    for index, entry in enumerate(history, 1):
        if entry["status"] != "reached":
            continue
        path = directory / (entry["id"] + ".json")
        case = json.loads(path.read_text())
        exact([case["model"], case["family"], case["goal"], case["action"]],
              [model, "history", entry["id"], entry["goal"]], "saved goal")
        exact(case["stages"], entry["stages"], "saved prefix")
        inputs = [dict(action="State::next", args=[], expect="taken")] * index
        exact(case["inputs"], inputs, "saved inputs")
        files.append(path)
    require(len(set(files)) == len(files), "duplicate saved goal")
    require(set(directory.glob("*.json")) == {*files, directory / "goals.json"}, "wrong case files")
    return files


def discriminate_inputs(model: str, code: int, report: dict, directory: Path) -> None:
    """Keep the final trace step and saved input consistent, but wrong for the source."""
    for field, value in (("action", "State::init"), ("args", [1])):
        changed = deepcopy(report)
        history = changed["coverage"]["history"]
        last = history[-1]
        last["trace"][-1][field] = value
        with tempfile.TemporaryDirectory() as tmp:
            copy = shutil.copytree(directory, Path(tmp) / model)
            target = copy / (last["id"] + ".json")
            case = json.loads(target.read_text())
            case["inputs"][-1][field] = value
            target.write_text(json.dumps(case))
            expect_rejection(model, f"coordinated {field} in trace",
                             lambda: check_history(model, code, changed))
            expect_rejection(model, f"coordinated {field} in saved case",
                             lambda: saved_cases(model, copy, history))


def replay(binary: str, model: str, directory: Path, files: list[Path]) -> None:
    def check(expected_exit: int, agree: list[Path], conflicts: list[dict]) -> None:
        code, result = invoke(binary, "cases", "check", directory)
        exact(code, expected_exit, "replay exit")
        exact(result["model"], model, "replay model")
        exact(result["cases"], len(files), "case count")
        exact(result["agree"], sorted(path.name for path in agree), "agreeing cases")
        exact(result["conflicts"], conflicts, "conflicting cases")

    check(0, files, [])
    if model == "field_ok":
        return
    target = files[-1]
    case = json.loads(target.read_text())
    first = case["stages"][0]
    if model == "keyed_ok":
        first["key"] = False
    else:
        # Keep both inputs and the final offset. The depths still add up,
        # but ready is false at init, even though full holds after two steps.
        first.update(input_index=0, depth=0)
        case["stages"][1]["depth"] = 2
    target.write_text(json.dumps(case))
    why = "history stage 1 (Counter::ready) is false at this key and prefix"
    check(21, files[:-1], [dict(case=target.name, input=first["input_index"], why=why)])


def controls(binary: str) -> None:
    with tempfile.TemporaryDirectory() as tmp:
        for stem in ("field", "keyed", "ladder"):
            spec = Path(__file__).with_name(stem + ".spock").resolve()
            for suffix in ("_ok", "_bad"):
                model = stem + suffix
                directory = Path(tmp).joinpath(model)
                code, report = invoke(binary, "check", spec, "--model", model,
                                      "--experimental-history-goals", "--cover", "history",
                                      "--cases", directory)
                exact(report["spec"], str(spec), "requested fixture")
                check_history(model, code, report)
                discriminate(model, code, report)
                files = saved_cases(model, directory, report["coverage"]["history"])
                if suffix == "_ok":
                    discriminate_inputs(model, code, report, directory)
                    replay(binary, model, directory, files)


if __name__ == "__main__":
    controls(sys.argv[1])
