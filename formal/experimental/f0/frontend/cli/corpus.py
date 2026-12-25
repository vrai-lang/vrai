"""Black-box CLI measurements. Only this test harness reads expected outcomes."""
from collections import Counter
from collections.abc import Callable, Iterable
from concurrent.futures import ThreadPoolExecutor
import csv
import json
from math import ceil
import os
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile
from time import perf_counter_ns

import check

judge = runpy.run_path(str(check.HERE.parent / "v11/differential.py"))["judge"]

ROOT = check.HERE.parents[4]
BINARY = Path(sys.argv[1]).resolve()
OUT = Path(sys.argv[2]).resolve()
WORKERS = int(sys.argv[3])
Key = tuple[str, str]


def ledger(path: str) -> dict[Key, dict[str, str]]:
    with (check.HERE.parent / path).open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    indexed = {(r["entry"], r["model"]): r for r in rows}
    assert len(indexed) == len(rows), "duplicate identity"
    return indexed


ALL = ledger("census/unified/unified.tsv")
EXPECTED = ledger("review/outcomes.tsv")
COVERAGE = ledger("census/unified/coverage.tsv")
CURRENT = ledger("ledger/coverage.tsv")
STATEMENTS = json.loads(check.REVIEW.read_text())["statements"]
# The ordinary check lists every state. A symbolic proof may be of a model with more than this.
SEARCHABLE = 1_000_000
EXIT = {"verified-full": 0, "verified-full-constrained": 0, "verified-projected": 0,
        "refuted": 1, "unverified": 15, "assumptions-checked": 0, "assumptions-refuted": 1}


def invoke(key: Key, home: Path, mode: str) -> dict:
    entry, model = key
    cmd = [BINARY, "check", entry, "--model", model,
           "--experimental-source-certificate", "--experimental-allow-projection"]
    with tempfile.TemporaryDirectory() as tmp:
        spent = Path(tmp) / "costs.jsonl"
        start = perf_counter_ns()
        proc = subprocess.run(cmd, cwd=ROOT, env=dict(os.environ, HOME=str(home), SPOCK_SOURCE_COSTS=str(spent)),
                              capture_output=True, timeout=7200)
        ms = (perf_counter_ns() - start) // 1_000_000
        # One entry for each attempt, the last one for the result: proposal, replay and audit apart from each other.
        costs = [json.loads(line) for line in spent.read_text().splitlines()] if spent.exists() else []
    assert not proc.stderr, (key, proc.stderr[:500])
    record = json.loads(proc.stdout)
    result = record.pop("result")
    assert record == dict(experimental=True, unsigned=True, model=model)
    status = result["status"]
    assert proc.returncode == EXIT[status]
    # The receipt is about this request, so it is no part of what two versions have in common.
    receipt = result.pop("receipt", None)
    assert (receipt is None) == (status == "unverified") and (receipt is None or receipt["statement"] in STATEMENTS), key
    if status == "unverified":
        assert result["reason"] and set(result) == {"status", "scope", "reason"}
    elif stateless(result):
        # A claim about assumptions is about no state, so it has no scope, no trace and no engine.
        assert result["semantics"] == "v1.1" and result["assumptions"]
        assert set(result) - {"failure"} == {"status", "semantics", "assumptions", "omitted"}
    else:
        assert (result["engine"], result["semantics"]) in (
            ("finite", "v1.1"), ("induction", "v1.1"))
    row = dict(entry=entry, model=model, ms=ms, result=result, costs=costs,
               statement=receipt["statement"] if receipt else None)
    print(mode, entry, model, ms, status, result.get("reason", ""), flush=True)
    return row


def cold(key: Key) -> dict:
    with tempfile.TemporaryDirectory() as tmp:
        home = Path(tmp)
        row = invoke(key, home, "cold")
        assert not list(home.rglob("verified.json"))
        return row


def batch(name: str, keys: Iterable[Key], run: Callable[[Key], dict], workers: int) -> None:
    with ThreadPoolExecutor(workers) as pool, (OUT / (name + ".jsonl")).open("x") as stream:
        for row in pool.map(run, keys):
            print(json.dumps(row), file=stream, flush=True)


def settings(text: str) -> tuple[list[list], list[list]]:
    """Read `properties@4,refines@3:target:map`. The ledgers list refinements last, and the CLI
    lists every setting once by position, with the paths of each request in `pending`."""
    omitted, pending = set(), []
    for item in text.split(",") if text != "-" else []:
        setting, _, paths = item.partition(":")
        name, pos = setting.split("@")
        omitted.add((int(pos), name))
        if name == "refines":
            target, mapping = re.split(r"(?<!:):(?!:)", paths)
            pending.append([int(pos), target.split("::"), mapping.split("::")])
    return [[name, pos] for pos, name in sorted(omitted)], pending


def expected(key: Key) -> dict | None:
    """What the proof ledger concludes: status, omitted settings, constraints, failure, states."""
    row = CURRENT[key]
    if row["outcome"] not in ("safe", "violation"):
        return None
    failure = None
    if row["outcome"] == "violation":
        kind, _, slot = row["failure"].partition(":")
        assert kind == "false", row
        failure = {"predicateFalse": {"slot": int(slot)}}
    omitted, pending = settings(row["exclusions"])
    found = dict(scope=row["scope"], omitted=omitted, constraints=settings(row["constraints"])[0], pending=pending)
    full = "verified-full-constrained" if found["constraints"] else "verified-full"
    status = "refuted" if failure else full if found["scope"] == "full" else "verified-projected"
    # A symbolic proof counts no states, so there may be only a bound, or none.
    return dict(found, status=status, failure=failure, states=int(row["states"]) if row["states"].isdigit() else None)


def step_failure(result: dict) -> tuple[str, int] | None:
    """The kind and the slot of a failing step. No proof ledger has one: their proofs are about states."""
    for kind, value in (result.get("failure") or {}).items() if isinstance(result.get("failure"), dict) else ():
        if kind in ("stepPropertyFalse", "stepPropertyFault"):
            return kind, value["slot"]
    return None


def map_failure(result: dict) -> tuple[str, dict] | None:
    """How a request of `refines` fails, and its occurrence. No proof ledger has one either."""
    for kind, value in (result.get("failure") or {}).items() if isinstance(result.get("failure"), dict) else ():
        if kind in ("refinementStart", "refinementStep", "fairnessFalse"):
            return kind, {name: value[name] for name in ("position", "index")}
    return None


def property_failure(result: dict) -> dict | None:
    """The occurrence of a property that fails. No proof ledger judges any."""
    failure = result.get("failure")
    return failure.get("propertyFalse") if isinstance(failure, dict) else None


def fairness(result: dict) -> dict | None:
    """What a claim says of its properties and fair requests, from whichever statement read the fairness."""
    said = [result[name] for name in ("temporal", "fair", "behavior") if name in result]
    assert len(said) < 2 or "behavior" not in result, result
    # A claim may have both older parts. They are about one fairness, so they share the request and the lasso.
    return {name: value for part in said for name, value in part.items()} if said else None


def without(want: dict, *closed: str) -> dict:
    """The conclusion without these omissions."""
    return dict(want, omitted=[entry for entry in want["omitted"] if entry[0] not in closed])


def fairly(want: dict, result: dict) -> dict:
    """The same for a claim that reads the fairness, to decide properties or requests. The setting `properties` is open
    as long as one of them is. The fairness is open as long as a property or a request is, if a clause of it stands for
    nothing, and if what fails is a start or a step, which no fairness is about."""
    said, failed = fairness(result), property_failure(result)
    entries, broken = said.get("properties", []), map_failure(result)
    looped = failed is not None or broken is not None and broken[0] == "fairnessFalse"
    decided = [e for e in entries if not e["open"]]
    assert decided or any(not e["open"] for e in said.get("requests", [])), result
    if entries:
        position = next(pos for name, pos in want["omitted"] if name == "properties")
        assert [(e["position"], e["index"]) for e in entries] == [(position, i) for i in range(len(entries))], (want, result)
        assert all(e["standing"] == "selected" for e in decided), result
    if result["status"] == "refuted":
        assert failed is not None or broken is not None, result
        assert [dict(position=e["position"], index=e["index"]) for e in decided] == ([failed] if failed else []), result
    assert looped == ("lasso" in said) and (not looped or len(said["lasso"]["states"]) == result["states"]), result
    if entries and len(decided) == len(entries):
        want = without(want, "properties")
    left = want["pending"] or said.get("vacant") or any(name == "properties" for name, _ in want["omitted"])
    return want if left or result["status"] == "refuted" and not looped else without(want, "fairness")


def reduced(want: dict, result: dict) -> dict:
    """The same for a claim that covers the symmetry. It counts the states of the whole graph, as the ledger does."""
    symmetry = result["symmetry"]
    assert ["symmetry", symmetry["position"]] in want["omitted"], (want, result)
    assert ("states" in symmetry) == (result["status"] != "refuted"), result
    assert symmetry.get("states", want["states"]) == want["states"], (want, result)
    return without(want, "symmetry")


def ranked(want: dict, result: dict) -> dict:
    """The same for a claim about one ranking. It covers the fairness and is never full. The ledger has no number of
    properties or rankings, so whether a setting has another entry, which stays open, is what the binary compared."""
    ranking, left = result["ranking"], [name for name, _ in result["scope"]["omitted"]]
    assert result["status"] == "verified-projected" and result["engine"] == "induction", result
    for name, at in (("fairness", "fairness"), ("properties", "properties"), ("rankings", "position")):
        assert [name, ranking[at]] in want["omitted"], (want, result)
    return without(want, "fairness", *{"properties", "rankings"} - set(left))


def judged(want: dict, result: dict) -> dict:
    """The omissions of the ledger without the requests that the outcome decides. It has every request of the
    source, and all are pending there. One that is open must have a reason."""
    entries, failed = result["refinements"], map_failure(result)
    asked = {e["index"]: e for e in (fairness(result) or {}).get("requests", [])}
    assert not asked or asked.keys() == {e["index"] for e in entries}, result
    assert [[e["position"], e["spec"], e["map"]] for e in entries] == want["pending"], (want, result)
    assert [e["index"] for e in entries] == list(range(len(entries))), result
    for e in entries:
        fair = asked.get(e["index"])
        assert not fair or (fair["position"], fair["open"]) == (e["position"], e["open"]), result
        # A request whose spec states a fairness is decided only by a claim about its clauses.
        clauses = e["standing"] == "fair" and fair and not fair["open"] and "selected" in fair["standing"]
        decided = (e["standing"] == "selected" or bool(clauses) if result["status"] != "refuted" else
                   failed is not None and failed[1] == dict(position=e["position"], index=e["index"]))
        assert e["open"] != decided and (e["standing"] in ("selected", "fair") or "unsupported" in e["standing"]), result
    pending = [[e["position"], e["spec"], e["map"]] for e in entries if e["open"]]
    omitted = [entry for entry in want["omitted"] if entry[0] != "refines" or pending]
    return dict(want, omitted=omitted, pending=pending)


def widened(want: dict, result: dict) -> dict:
    """The ledger's conclusion for a claim that covers the step properties or the symmetry, judges requests of `refines`,
    decides properties or proves a ranking, which its proofs omit. What is covered is then no omission, and a step, a
    request or a property may fail although every state is safe. Nothing else changes."""
    steps = result.get("step_properties")
    if steps is None and not {"refinements", "temporal", "fair", "behavior", "symmetry", "ranking"} & result.keys():
        return want
    if steps is not None:
        setting = ["step_properties", steps["position"]]
        assert setting in want["omitted"], (want, result)
        want = dict(want, omitted=[entry for entry in want["omitted"] if entry != setting])
    if "refinements" in result:
        want = judged(want, result)
    if fairness(result):
        want = fairly(want, result)
    if "symmetry" in result:
        want = reduced(want, result)
    if "ranking" in result:
        want = ranked(want, result)
    full = "verified-full-constrained" if want["constraints"] else "verified-full"
    status = "refuted" if want["failure"] else "verified-projected" if want["omitted"] else full
    want = dict(want, status=status)
    if (step_failure(result) or map_failure(result) or property_failure(result)) and not want["failure"]:
        want.update(status="refuted", failure=result["failure"], states=result["states"])
    return want


def stateless(result: dict) -> bool:
    return result["status"].startswith("assumptions-")


def refused(result: dict) -> bool:
    return result["status"] == "unverified" and result["reason"].startswith("engine refused: ")


def parity(key: Key, result: dict) -> None:
    """A conclusion must be the ledger's conclusion. Where it has none, `stock` still judges it."""
    want = expected(key)
    if result["status"] == "unverified" or not want:
        return
    want = widened(want, result)
    assert result["status"] == want["status"], (key, want, result)
    if want["failure"]:
        assert (result["failure"], result["states"]) == (want["failure"], want["states"]), (key, result)
    scope = result.get("scope", {"omitted": [], "constraints": [], "pending": []})
    assert scope == {name: want[name] for name in scope}, (key, scope, want)


def stock_step(key: Key, result: dict) -> str:
    """The ordinary check must report the same property, after a trace of the same length. If the property
    faults, its trace ends at the source of the step."""
    kind, slot = step_failure(result)
    proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                          capture_output=True, timeout=60)
    answer = json.loads(proc.stdout)
    outcome, length = answer["outcome"], len(answer["trace"])
    if kind == "stepPropertyFalse":
        same = (outcome["kind"], length) == ("step_property", result["states"])
        same = same and outcome["name"].split("::")[-1] == result["step_properties"]["names"][slot]
    else:
        same = (outcome["kind"], length) == ("error", result["states"] - 1)
    assert same, (key, outcome, length, result)
    return "agrees on the step property"


def stock_map(key: Key, result: dict) -> str:
    """The same for a request of `refines`. The ordinary check names it by its spec and its map, and puts one that
    fails on a step among the step properties. One that fails at a start or on a behavior is among the properties."""
    kind, at = map_failure(result)
    proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                          capture_output=True, timeout=60)
    answer = json.loads(proc.stdout)
    outcome, entry = answer["outcome"], result["refinements"][at["index"]]
    spec, mapping = entry["spec"][-1].split("#")[-1], entry["map"][-1]
    form = rf"refines (\S+::)?{re.escape(spec)} via (\S+::)?{re.escape(mapping)}"
    form += {"refinementStart": ": initial states", "fairnessFalse": r": fairness( \d+)?"}.get(kind, "")
    same = (outcome["kind"], len(answer["trace"])) == (
        "step_property" if kind == "refinementStep" else "property", result["states"])
    assert same and re.fullmatch(form, outcome["name"]), (key, outcome, result)
    return "agrees on the refinement"


def stock_property(key: Key, result: dict) -> str:
    """The ordinary check must say that a property fails. If it shows a loop, that is the one of the claim. If a state
    is enough, it shows only the way there, and may call the property an invariant."""
    proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                          capture_output=True, timeout=60)
    answer = json.loads(proc.stdout)
    kind, length, lasso = answer["outcome"]["kind"], len(answer["trace"]), fairness(result)["lasso"]
    if "back_to" in answer:
        back = length - 1 if lasso["back"] is None else lasso["back"]
        same = (kind, length, answer["back_to"]) == ("property", result["states"], back)
    else:
        same = kind in ("property", "invariant") and length <= result["states"]
    assert same, (key, answer["outcome"], length, answer.get("back_to"), result)
    return "agrees on the property"


def stock_assumptions(key: Key, result: dict) -> str:
    """The ordinary check must say the same of the assumptions, without any trace. It names one that is false, and
    not one that is undefined."""
    proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                          capture_output=True, timeout=600)
    answer = json.loads(proc.stdout)
    outcome, failure = answer["outcome"], result.get("failure")
    if failure is None:
        same = outcome["kind"] == "ok"
    elif "false" in failure:
        name = result["assumptions"][failure["false"]]["name"]
        same = outcome["kind"] == "assumption" and outcome["name"].split("::")[-1] == name.split("::")[-1]
    else:
        same = (outcome["kind"], outcome.get("cause")) == ("error", "undefined")
    assert same and not answer["trace"], (key, outcome, result)
    return "agrees on the assumptions"


def stock(key: Key, result: dict) -> str:
    """Compare one result with the ordinary check by the same binary."""
    row = dict(entry=key[0], model=key[1], outcome="safe", states="0", exclusions="-")
    if refused(result):
        # The ordinary check must not have searched the model either.
        proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                              capture_output=True, timeout=60)
        answer = json.loads(proc.stdout)
        if "unbound" in result["reason"]:
            assert "obligations" in answer and "distinct" not in answer, (key, answer)
            return "engine cannot search it, SMT obligations only"
        assert answer["outcome"]["kind"] == "error" and proc.returncode, (key, answer)
        return "engine refuses"
    if stateless(result):
        return stock_assumptions(key, result)
    if step_failure(result):
        return stock_step(key, result)
    if map_failure(result):
        return stock_map(key, result)
    if property_failure(result):
        return stock_property(key, result)
    want = expected(key)
    if result["engine"] == "induction":
        assert want, (key, "a symbolic proof that no ledger has")
        if want["states"] is None or want["states"] > SEARCHABLE:
            return "symbolic, too large for the ordinary check"
    omitted = result.get("scope", {"omitted": []})["omitted"]
    row.update(outcome="violation" if result["status"] == "refuted" else "safe",
               exclusions=",".join(f"{name}@{pos}" for name, pos in omitted) or "-")
    if "symmetry" in result:
        # The claim covers it, and counts every renaming of a state. The engine counts one of them.
        row["exclusions"] += f",symmetry@{result['symmetry']['position']}"
    if want:
        row["states"] = str(want["states"])
    else:
        # A safe result does not report its states, so only the verdict can be compared.
        proc = subprocess.run([BINARY, "check", key[0], "--model", key[1], "--json", "--no-cache"], cwd=ROOT,
                              capture_output=True, timeout=60)
        row["states"] = str(result.get("states") or json.loads(proc.stdout)["distinct"])
    verdict, note = judge(row, BINARY)
    assert verdict.startswith("agrees"), (key, verdict, note)
    return verdict if want else f"{verdict}, in no proof ledger"


def not_run() -> set[Key]:
    """Models that a run left out on purpose, listed in OUT/deferred.tsv. They have no result."""
    if not (OUT / "deferred.tsv").exists():
        return set()
    with (OUT / "deferred.tsv").open() as stream:
        keys = {(row["entry"], row["model"]) for row in csv.DictReader(stream, delimiter="\t")}
    assert keys <= ALL.keys() - EXPECTED.keys(), keys
    return keys


def read_run(mode: str, keys: set[Key]) -> dict[Key, dict]:
    rows = [json.loads(line) for line in (OUT / (mode + ".jsonl")).read_text().splitlines()]
    runs = {(r["entry"], r["model"]): r for r in rows}
    assert len(rows) == len(runs) and runs.keys() == keys, mode
    if mode != "other":
        for key, row in runs.items():
            parity(key, row["result"])
        times = sorted(row["ms"] for row in rows)
        print(mode, len(times), "p50/p95 ms", [times[ceil(p * len(times)) - 1] for p in (.50, .95)])
    return runs


COLUMNS = ["entry", "model", "status", "engine", "semantics", "omitted", "constraints", "pending", "steps",
           "failure", "states", "reason", "warm_ms", "cold_ms"]


def cells(key: Key, row: dict, cold_ms: int | str) -> list:
    """The row of corpus.tsv for one result."""
    result = row["result"]
    scope = result.get("scope") or {k: result[k] for k in ("omitted",) if k in result}
    available = result["status"] != "unverified" or bool(scope)
    return [*key, result["status"], result.get("engine", "-"), result.get("semantics", "-"),
            *(json.dumps(scope.get(k, [])) if available else "-" for k in ("omitted", "constraints", "pending")),
            json.dumps(result["step_properties"]) if "step_properties" in result else "-",
            json.dumps(result.get("failure")), result.get("states", "-"), result.get("reason", "-"), row["ms"], cold_ms]


def chosen(names: list[str]) -> list[Key]:
    """Models by `file::model`. A partial run measures none of them cold, so its rows have no cold time."""
    keys = [key for key in ALL if f"{Path(key[0]).stem}::{key[1]}" in names]
    assert names and len(keys) == len(set(names)), keys
    return keys


def compared(keys: list[Key]) -> dict[Key, dict]:
    """The results of a partial run, once each has passed the checks of a full one."""
    pinned()
    runs = read_run("some", set(keys))
    asked = [key for key in keys if runs[key]["result"]["status"] != "unverified" or refused(runs[key]["result"])]
    with ThreadPoolExecutor(6) as pool:
        print("ordinary check", Counter(pool.map(lambda key: stock(key, runs[key]["result"]), asked)))
    print("compared", len(runs), "models", Counter(r["result"]["status"] for r in runs.values()))
    return runs


def update(runs: dict[Key, dict]) -> None:
    """Replace the rows of these models in the corpus.tsv beside this file. The others stay as the last
    full run left them."""
    ledger_ = check.HERE / "corpus.tsv"
    with ledger_.open() as stream:
        head, *rows = csv.reader(stream, delimiter="\t")
    assert head == COLUMNS and [tuple(row[:2]) for row in rows] == list(ALL)
    with ledger_.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(COLUMNS)
        for row in rows:
            key = (row[0], row[1])
            writer.writerow(cells(key, runs[key], "-") if key in runs else row)
    print("replaced", len(runs), "of", len(rows), "rows")


def pinned() -> None:
    """Check the profile read-only. The CLI itself has no ledger dependency."""
    pins = json.loads((check.HERE.parent / "review/pins.json").read_text())
    for name, digest in pins["inputs"].items():
        assert check.digest(ROOT / name) == digest, name
    for name, digest in pins["frozen"].items():
        assert check.digest(ROOT / "formal/experimental/b0dep/b0-v1-source" / name) == digest, name
    print(len(pins["inputs"]), "pinned inputs unchanged")


def report() -> None:
    pinned()
    cold_runs = read_run("cold", set(EXPECTED))
    warm = read_run("warm", set(EXPECTED))
    skipped = not_run()
    runs = warm | read_run("other", ALL.keys() - EXPECTED.keys() - skipped)
    for key in EXPECTED:
        assert runs[key]["result"] == cold_runs[key]["result"], key
    for key, row in runs.items():
        parity(key, row["result"])
    # Everything v1.0.1 concluded still holds, unless `spock check` rejects the source.
    old = {key: row["distinct_canonical_outcome"] for key, row in COVERAGE.items()
           if row["distinct_canonical_outcome"] != "-"}
    lost = []
    for key, outcome in old.items():
        if key in skipped:
            lost.append("::".join(key) + " (not run)")
            continue
        result = runs[key]["result"]
        if refused(result):
            lost.append("::".join(key))
        else:
            # Those outcomes are about states. A step, a refinement or a property that fails says nothing against a
            # safe one.
            broken = result["status"] == "refuted" and not (
                step_failure(result) or map_failure(result) or property_failure(result))
            assert broken == (outcome == "violation"), (key, outcome, result)
            assert result["status"] != "unverified", (key, outcome, result)
    print(f"v1.0.1 outcomes kept {len(old) - len(lost)}/{len(old)}, engine refused or not run {lost}")
    claimed = [key for key, row in runs.items() if row["result"]["status"] != "unverified"]
    with ThreadPoolExecutor(6) as pool:
        asked = claimed + [key for key, row in runs.items() if refused(row["result"])]
        print("ordinary check", Counter(pool.map(lambda key: stock(key, runs[key]["result"]), asked)))
    for key in claimed:
        if not expected(key):
            print("in no proof ledger", *key, runs[key]["result"]["status"])
    # Outcomes that the ledger has and the CLI does not. It replays none of those over the cap.
    for key in ALL:
        if key in skipped:
            print("not run", *key, (expected(key) or {}).get("status", "in no proof ledger"))
        elif expected(key) and key not in claimed:
            print("no conclusion", *key, expected(key)["status"], runs[key]["result"]["reason"])
    steps = [row["result"] for row in runs.values() if "step_properties" in row["result"]]
    print("step properties covered", len(steps), Counter(
        "a step fails" if step_failure(r) else "a state fails" if r["status"] == "refuted" else
        "hold" if r["step_properties"]["names"] else "none listed" for r in steps))
    maps = [(row["result"], e) for row in runs.values() for e in row["result"].get("refinements", [])]
    print("requests of refines", len(maps), Counter(
        "pending, " + (e["standing"] if isinstance(e["standing"], str) else "unsupported") if e["open"] else
        "fails" if map_failure(r) else "holds" for r, e in maps))
    asked = [(row["result"], e) for row in runs.values()
             for e in (fairness(row["result"]) or {}).get("properties", [])]
    print("properties", len(asked), Counter(
        "open" if e["open"] else "fails" if property_failure(r) else "holds" for r, e in asked))
    counts, reasons = Counter(), Counter()
    with (OUT / "corpus.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(COLUMNS)
        for key in ALL:
            if key in skipped:
                counts["not-run"] += 1
                writer.writerow([*key, "not-run", *["-"] * 11])
                continue
            row = runs[key]
            result = row["result"]
            counts[result["status"]] += 1
            if result.get("reason"):
                reasons[result["reason"].partition(":")[0]] += 1
            writer.writerow(cells(key, row, cold_runs.get(key, {}).get("ms", "-")))
    print(len(claimed), "conclusions", counts, reasons)


def main(mode: str, names: list[str]) -> None:
    if not __debug__:
        sys.exit("corpus checks require assertions")
    assert len(ALL) == 294 and len(EXPECTED) == 47 and EXPECTED.keys() <= ALL.keys() == COVERAGE.keys() == CURRENT.keys()
    os.environ.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    os.environ["PATH"] = str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"]
    os.environ.pop("SPOCK_SOURCE_TIMEOUT_MS", None)
    OUT.mkdir(parents=True, exist_ok=True)
    if mode == "cold":
        # Spread related models across batches instead of running a whole
        # family of memory-intensive replays at the same time.
        keys = list(EXPECTED)
        order = [key for i in range(WORKERS) for key in keys[i::WORKERS]]
        batch("cold", order, cold, WORKERS)
    elif mode in ("warm", "other", "some", "compare"):
        with tempfile.TemporaryDirectory() as tmp:
            home = Path(tmp)
            os.environ["HOME"] = tmp
            check.library(check.compiler())
            if mode == "warm":
                batch(mode, EXPECTED, lambda key: invoke(key, home, mode), 1)
            elif mode in ("some", "compare"):
                batch("some", chosen(names), lambda key: invoke(key, home, mode), WORKERS)
            else:
                # What the v1.1 ledger could not decide takes longest, so it goes last.
                other = sorted((key for key in ALL if key not in EXPECTED),
                               key=lambda key: CURRENT[key]["outcome"] == "loaded")
                batch(mode, other, lambda key: invoke(key, home, mode), WORKERS)
            assert not list(home.rglob("verified.json"))
        if mode in ("some", "compare"):
            runs = compared(chosen(names))
            if mode == "some":
                update(runs)
    elif mode == "report":
        report()
    else:
        raise ValueError(mode)


if __name__ == "__main__":
    main(sys.argv[4], sys.argv[5:])
