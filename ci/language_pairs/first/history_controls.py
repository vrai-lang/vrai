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


def saved_cases(model: str, directory: Path, report: dict) -> list[Path]:
    """Check a fresh --cases directory. Later runs can retain cases even for misses."""
    def check_source(data: dict, label: str) -> None:
        # These single-file fixtures use the inferred import root.
        exact([data["version"], data["model"], data["spec"], data.get("root")],
              [1, model, report["spec"], None], label)

    coverage = report["coverage"]
    manifest = json.loads((directory / "goals.json").read_text())
    check_source(manifest, "manifest source")
    exact(manifest["complete"], coverage["complete"], "manifest completeness")
    exact(coverage["truncated"], [], "truncated goals")
    exact(manifest["truncated"], coverage["truncated"], "manifest truncation")

    history = coverage["history"]
    ids = {entry["id"] for entry in history}
    require(len(ids) == len(history), "duplicate reported history id")
    rows = [g for g in manifest["goals"] if g["family"] == "history"]
    goals = {row["id"]: row for row in rows}
    require(len(goals) == len(rows), "duplicate manifest history id")
    require(goals.keys() == ids, "missing or unexpected manifest history goal")

    files = []
    for index, entry in enumerate(history, 1):
        path = directory / (entry["id"] + ".json")
        reached = entry["status"] == "reached"
        row = goals[entry["id"]]
        exact([row["action"], row["describes"], row["status"], row["case"]],
              [entry["goal"], entry["body"], entry["status"], path.name if reached else None],
              f"manifest history goal {entry['id']}")
        if not reached:
            require(not path.exists(), "saved case on a fresh miss")
            continue
        require(path.is_file(), f"missing saved case {path.name}")
        case = json.loads(path.read_text())
        check_source(case, "case source")
        exact([case["family"], case["goal"], case["action"], case["describes"], case["source"]],
              ["history", entry["id"], entry["goal"], entry["body"], "generated"], "saved goal")
        exact(case["stages"], entry["stages"], "saved prefix")
        inputs = [dict(action="State::next", args=[], expect="taken")] * index
        exact(case["inputs"], inputs, "saved inputs")
        files.append(path)
    names = {g["case"] for g in manifest["goals"] if g["case"] is not None}
    require({p.name for p in directory.glob("*.json")} == {*names, "goals.json"}, "wrong case files")
    cases = coverage["cases"]
    exact(sorted(cases["written"]), sorted(names), "new case files")
    exact([cases["identical"], cases["conflicts"]], [[], []], "retained cases in fresh directory")
    return files


def discriminate_manifest(model: str, report: dict, directory: Path) -> None:
    """Change only the manifest in a disposable copy, keeping every case intact."""
    with tempfile.TemporaryDirectory() as tmp:
        copy = shutil.copytree(directory, Path(tmp) / model)
        path = copy / "goals.json"
        manifest = json.loads(path.read_text())
        history = [g for g in manifest["goals"] if g["family"] == "history"]
        other = [g for g in manifest["goals"] if g["family"] != "history"]

        def reject(label: str, **changes: object) -> None:
            path.write_text(json.dumps({**manifest, **changes}))
            expect_rejection(model, label, lambda: saved_cases(model, copy, report))

        def reject_goals(label: str, *rows: dict) -> None:
            reject(label, goals=[*other, *rows])

        reject("integer completeness", complete=1)
        if model == "ladder_ok":
            first, second = history
            reject_goals("swapped history cases", dict(first, case=second["case"]),
                         dict(second, case=first["case"]))
            reject_goals("duplicate history row", first, second, first)
            reject_goals("missing history row", first)
            reject_goals("wrong manifest action", first, dict(second, action=first["action"]))
            reject_goals("wrong manifest description", first, dict(second, describes=first["describes"]))
            reject("wrong manifest model", model="ladder_bad")
            reject("wrong manifest spec", spec=report["spec"] + ".other")
            reject("truncated manifest", truncated=["history"])

            # Action misses have neither a history ID nor a case. Row order is incidental.
            action = dict(family="action", action="State::unused", describes="State::unused",
                          status="unreachable", case=None)
            path.write_text(json.dumps({**manifest, "goals": [*other, second, action, first]}))
            saved_cases(model, copy, report)
        elif history[-1]["status"] != "reached":
            miss = history[-1]
            reject_goals("miss listed as reached", *history[:-1], dict(miss, status="reached"))
            reject_goals("case on a miss", *history[:-1], dict(miss, case=miss["id"] + ".json"))
            if model == "ladder_bad":
                fake = dict(miss, status="reached", case=history[0]["case"])
                reject_goals("miss claiming the first hit", history[0], fake)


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
                             lambda: saved_cases(model, copy, changed))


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
                try:
                    exact(report["coverage"]["cases"]["dir"], str(directory), "requested case directory")
                    files = saved_cases(model, directory, report)
                except Exception:
                    # Keep the producer's bytes on failure before the temporary directory goes away.
                    for path in sorted(directory.glob("*.json")):
                        print(model, path.name, path.read_bytes(), flush=True)
                    raise
                discriminate_manifest(model, report, directory)
                if suffix == "_ok":
                    discriminate_inputs(model, code, report, directory)
                    copy = shutil.copytree(directory, Path(tmp) / (model + "_replay"))
                    replay(binary, model, copy, [copy / path.name for path in files])


if __name__ == "__main__":
    controls(sys.argv[1])
