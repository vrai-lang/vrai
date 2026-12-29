"""Diagnostic pairs only. The matrix snapshot and its grader are independent."""
import csv
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import candidate_checks
from cases import BIN, DUMPS, FLAGS
from inventory import require
from probe_attempts import check_attempts
from run import invoke
from validate import CORPUS

HERE = Path("ci/language_pairs/last")


def probe(entry: str, model: str, log: Path) -> dict:
    # Keep raw grades and lowering failures, which run.collect does not retain.
    lower = []
    for tool in DUMPS:
        code, graph = invoke([tool, entry])
        require(code == 0 and graph.get("entry") == entry and "lowered" in graph, graph.get("error"))
        lower.append(graph["lowered"][model])
    cmd = [BIN, "check", entry, "--model", model]
    log.write_text("")
    results = {}
    for key, flags in (("ordinary", ["--json", "--no-cache"]), ("experimental", FLAGS)):
        proc = subprocess.run(cmd + flags, text=True, capture_output=True)
        results[key] = [proc.returncode, json.loads(proc.stdout) if proc.stdout else None, proc.stderr]
    attempts = [json.loads(line) for line in log.read_text().splitlines()]
    return dict(entry=entry, model=model, lower=lower, attempts=attempts, **results)


def ordinary(row: dict, data: dict, bad: bool) -> None:
    model = data["model"]
    code, stock, err = data["ordinary"]
    require(type(code) is int, (model, code))
    require(stock["model"] == model and stock["spec"] == data["entry"], model)
    outcome = stock["outcome"]
    if row["negative"] == "unbound":
        # The CLI can switch to an abstract proof. The two dumpers always
        # require a finite domain. Keep solver availability visible.
        require(all("needs atoms for Seat" in reason for reason in data["lower"]), model)
        require(outcome["kind"] == ("failed" if bad else "proved")
                and code == int(bad) and stock["unknown"] == 0, outcome)
        if bad:
            failure, = stock["failures"]
            require(failure["kind"] == "step_inductive" and failure["target"] == "State::fits"
                    and len(failure["post"]["state"]["occupied"]) == 2, failure)
        return
    require(data["lower"] == [None, None], data["lower"])
    if row["id"] == "setting.view":
        require(code == 150 and "doesn't check views" in outcome["message"], outcome)
        return
    require(not err and not stock["unchecked"], (err, stock["unchecked"]))
    if bad and row["negative"] == "empty_init":
        require(outcome["kind"] == "error" and outcome["cause"] == "empty_init", outcome)
    elif bad:
        kind, name = row["negative"].split(":", 1)
        require(outcome == dict(kind=kind, name=name), outcome)
    else:
        require(outcome == dict(kind="ok"), outcome)
    expects_failure = row["id"].startswith("expect.") and row["id"] != "expect.ok"
    matched = bad == expects_failure
    require(stock["expectation_matched"] is matched and code == int(not matched), model)


def check(row: dict, data: dict, bad: bool) -> None:
    model = data["model"]
    code, stock, _ = data["ordinary"]
    exit_code, answer, diagnostic = data["experimental"]
    result = answer["result"]
    status = result["status"]
    print(model, code, stock["outcome"], exit_code, status,
          result.get("reason") or result.get("scope", {}).get("omitted", []), flush=True)
    ordinary(row, data, bad)
    require(not diagnostic and answer["model"] == model and answer["profile"] == CORPUS["PROFILE"]
            and type(exit_code) is int and exit_code == CORPUS["EXIT"][status], model)
    # The shared judge rejects the CLI's extra field for these two bare
    # expectations. Preserve the response intact as a reproduction.
    try:
        CORPUS["shaped"](result)
    except AssertionError:
        if "omissions" not in result:
            raise
        expected = row["id"].removeprefix("expect.")
        require(expected in ("ok", "empty_init") and stock["expected"] == expected, model)
        setting, = result["scope"]["omitted"]
        require(setting[0] == "expect" and result["omissions"] == [
            {"setting": setting, "reason": {"test-expectation": expected}}], model)
        # Isolate the incompatible field. Any other schema error must still fail.
        CORPUS["shaped"]({k: v for k, v in result.items() if k != "omissions"})
        print(model, "shared validator rejected this response", result["omissions"])
    refusal = {
        "setting.view": "doesn't check views",
        "TypeDefKind.Abstract": "needs atoms for Seat",
    }
    if bad:
        refusal.update({"expect.empty_init": "no initial state was generated",
                        "setting.assumptions": "assumption 0 is false"})
    if row["id"] in refusal:
        require(status == "unverified" and refusal[row["id"]] in result["reason"], result)
        return
    require(status != "unverified", result)
    check_attempts(data["attempts"], model, result)
    omitted = [key for key, _ in result.get("scope", {}).get("omitted", [])]
    expected_omissions = row["omitted_bad" if bad else "omitted_ok"]
    require((" ".join(omitted) or "-") == expected_omissions, (model, omitted))
    if "properties" in omitted or (omitted and not bad):
        require(status == "verified-projected", model)
        return
    require(status != "verified-projected", model)
    require(bad == (status in {"refuted", "assumptions-refuted"}), model)
    key = row["id"]
    if key in candidate_checks.FAIR_REACH:
        # A matching receipt can still name the other bound or a different
        # property. Only the final audit needs flattened process counts.
        *earlier, final = data["attempts"]
        audit = dict(final, audit=final["audit"]["processes"], replay=final["replay"]["processes"])
        case = dict(attempts=[*earlier, audit], stock=[code, stock])
        states = candidate_checks.ordinary(key, case, bad)
        candidate_checks.check_extended(key, case, model, result, result["receipt"]["request"], states, bad)
        return
    if bad:
        failure = {"invariant": "predicateFalse", "step_property": "stepPropertyFalse",
                   "property": "propertyFalse", "assumption": "false"}
        if row["id"] == "Temporal.Step":
            # The engine classifies the failure by predicate arity. The
            # source claim identifies the written properties occurrence.
            require(result["failure"] == {"propertyFalse": dict(position=2, index=0)}, model)
            require(result["behavior"]["lasso"]["states"] == [dict(n=0), dict(n=2)], model)
        else:
            require(failure[stock["outcome"]["kind"]] in result["failure"], model)


def main(ids: list[str]) -> None:
    with (HERE / "pairs.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    require(set(ids) <= {row["id"] for row in rows}, "unknown pair")
    require(len(rows) == len({row["id"] for row in rows}) == len({row["model"] for row in rows}), "duplicate pair")

    # Keep cold-cache linker warnings out of the first model's stderr.
    checker = CORPUS["check"]
    lean = checker.compiler()
    lib = checker.library(lean)
    for name in checker.DISCOVERY:
        checker.writer(lean, lib, name)

    failures = []
    with tempfile.TemporaryDirectory() as tmp, (HERE / "observations.jsonl").open("w") as output:
        log = Path(tmp) / "attempts.jsonl"
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        for row in rows:
            if ids and row["id"] not in ids:
                continue
            entry = str(HERE / (row["file"] + ".spock"))
            for suffix in ("_ok", "_bad"):
                model = row["model"] + suffix
                try:
                    data = probe(entry, model, log)
                    print(json.dumps(data), file=output, flush=True)
                    check(row, data, suffix == "_bad")
                except (AssertionError, KeyError, ValueError) as error:
                    failures.append((model, repr(error)[:300]))
    require(not failures, failures)


if __name__ == "__main__":
    main(sys.argv[1:])
