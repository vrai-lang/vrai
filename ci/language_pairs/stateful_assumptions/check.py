"""Observe the pre-init boundary. Only the stateless failure carries a receipt."""
import sys

if not __debug__:
    sys.exit("corpus checks require assertions")

from dataclasses import dataclass, replace
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from typing import Literal

from cases import BIN, DUMPS, FLAGS
from expansion import SOURCES
from grade_evidence import ORDINARY, exact
from inventory import require
from probe_attempts import check_attempts
from run import digest
from validate import CORPUS

FIXTURE = "ci/language_pairs/last/assumptions.spock"
DUMP = DUMPS[1]


@dataclass(frozen=True)
class Case:
    model: str
    expected: Literal["full", "stateless", "false", "fault", "init"]
    names: tuple[str, ...] = ("positive",)
    position: int = 1
    # Expected reader diagnostic only. Ordinary Spock reports a name, never a slot.
    stop: str = ""

    def occurrences(self) -> list[dict]:
        return [dict(position=self.position, index=i, name=name) for i, name in enumerate(self.names)]


ADMITTED = Case("admitted_bad", "false", stop="assumption 0 is false")
REPEATED = replace(ADMITTED, names=("yes", "positive", "positive"), stop="assumption 1 is false")


@dataclass(frozen=True)
class Target:
    case: Case
    entry: str
    files: dict[str, str]
    request: str


def variant(root: Path, case: Case, limit: int) -> None:
    # Only the parent changes. The inherited child still overrides just N.
    source = Path(FIXTURE).read_text()
    init = "init = State::init;"
    setting = f"assumptions = [{', '.join(case.names)}];"
    settings = [setting, init] if case.position == 1 else [init, setting]
    source = source.replace("assumptions = [positive];\n    " + init, "\n    ".join(settings))
    source = source.replace("State { n: N }", "State { n: 1 / N }")
    source = source.replace("N > 0", "N > threshold::LIMIT")
    source = source.replace("const N: Int;", """const N: Int;
fn yes() -> Bool { true }
fn fault() -> Bool { 1 / N == 1 }""")
    (root / "threshold.spock").write_text(f"const LIMIT: Int = {limit};\n")
    (root / "assumptions.spock").write_text("use threshold;\n" + source)


def occurrences(graph: dict, case: Case) -> list[dict]:
    """Read the ordered source list independently of the ordinary outcome."""
    models = {m["name"]["text"]: m for item in graph["files"][0]["ast"]["items"] if (m := item.get("Model"))}
    model = models[case.model]
    if case.expected != "full":
        override, = model["entries"]
        require(override["Const"]["name"]["text"] == "N", "wrong inherited binding")
        exact(override["Const"]["value"]["kind"], {"Int": 0}, "expected N = 0")
        model = models[model["base"]["text"]]
    require(model["base"] is None, "unexpected inheritance")
    (position, setting), = [(i, item["Set"]) for i, item in enumerate(model["entries"])
                            if "Set" in item and item["Set"]["key"]["text"] == "assumptions"]
    names = ["::".join(x["text"] for x in expr["kind"]["Path"]["segments"])
             for expr in setting["value"]["kind"]["Seq"]]
    return [dict(position=position, index=i, name=name) for i, name in enumerate(names)]


def request_digest(graph: dict, case: Case) -> str:
    # Reconstruct the CLI request for comparison only. Nothing here is sent to Spock.
    # A false assumption gives the state search no answer. An undefined evaluation
    # before a start gives an empty trace. Both still have a logged request digest.
    request = dict(graph=dict(graph, lowered={}), model=case.model, consent=True,
                   limit=10_000, hint=None, engine=None)
    if case.expected == "stateless":
        request.update(stateless=True, engine=dict(assumptions="false", index=0))
    elif case.expected == "full":
        nodes = [{"Struct": [0, [{"Int": n}]]} for n in (1, 0)]
        request["engine"] = dict(certificate=dict(constrained=False, nodes=nodes))
    elif case.expected in ("fault", "init"):
        request["engine"] = dict(trace=[])
    raw = json.dumps(request, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    return sha256(raw.encode()).hexdigest()


def observe(root: Path, entry: str, case: Case, log: Path) -> tuple[Target, dict]:
    paths = [entry] if entry == FIXTURE else [entry, "threshold.spock"]

    def files() -> dict[str, str]:
        return {name: digest(root / name) for name in paths}

    before = files()
    graph = CORPUS["decode_record"](subprocess.check_output([Path(DUMP).resolve(), entry], cwd=root))
    require(graph.get("entry") == entry and graph.get("lowered", {}).get(case.model, "missing") is None, graph)
    exact([f["path"] for f in graph["files"]], paths, "wrong source graph")
    target = Target(case, entry, before, request_digest(graph, case))
    calls = {}
    for mode, flags in (("ordinary", ORDINARY), ("f0", FLAGS)):
        command = [BIN, "check", entry, "--model", case.model, *flags]
        costs = log / f"{mode}.jsonl"
        costs.touch(exist_ok=False)
        inputs = files()
        order = occurrences(graph, case)
        proc = subprocess.run([Path(BIN).resolve(), *command[1:]], cwd=root, capture_output=True,
                              text=True, env=dict(os.environ, SPOCK_SOURCE_COSTS=str(costs.resolve())))
        raw = costs.read_text()
        print(log.name, mode, json.dumps(dict(command=command, files=inputs, source_assumptions=order,
                                              exit=proc.returncode)), flush=True)
        print(proc.stdout, proc.stderr, raw, sep="", flush=True)
        require(inputs == files() == before, "source changed during collection")
        calls[mode] = dict(command=command, files=inputs, source_assumptions=order, exit=proc.returncode,
                           report=CORPUS["decode_record"](proc.stdout),
                           attempts=[CORPUS["decode_record"](line) for line in raw.splitlines()])
    return target, calls


def ordinary(case: Case, entry: str, call: dict) -> None:
    report = call["report"]
    ok = case.expected == "full"
    require(report["spec"] == entry and report["model"] == case.model, "wrong ordinary target")
    require(report["expected"] == "ok" and report["passed"] is ok and report["expectation_matched"] is ok,
            "wrong ordinary assessment")
    exact([call["attempts"], report["unchecked"], report["trace"]], [[], [], []], "unexpected ordinary evidence")
    if ok:
        exact(report["distinct"], 2, "incomplete toggle")
    else:
        exact([report[k] for k in ("generated", "distinct", "depth")], [0, 0, 0], "reached a state")
    outcome = report["outcome"]
    if case.expected in ("fault", "init"):
        where = "evaluating fault" if case.expected == "fault" else "computing the initial states"
        exact(call["exit"], 150, "wrong error exit")
        require(outcome["kind"] == "error" and outcome["cause"] == "undefined"
                and outcome["message"] == f"{where}: division by zero", "wrong evaluation error")
    else:
        exact(call["exit"], int(not ok), "wrong ordinary exit")
        exact(outcome, dict(kind="ok") if ok else dict(kind="assumption", name="positive"), "wrong ordinary outcome")


def experimental(target: Target, call: dict) -> None:
    case, attempts = target.case, call["attempts"]
    report = call["report"]
    result = report["result"]
    exact(report, dict(model=case.model, experimental=True, unsigned=True, profile=CORPUS["PROFILE"],
                       result=result), "wrong f0 envelope")
    require(attempts and all(a["model"] == case.model and a["request"] == target.request for a in attempts),
            "wrong f0 request")
    if case.expected in ("false", "fault", "init"):
        exact(call["exit"], 15, "wrong unverified exit")
        exact(result, dict(status="unverified", reason=result.get("reason"),
                           scope=dict(omitted=[], constraints=[], pending=[])), "unexpected evidence on exit 15")
        # Match the reader's own stop separately from any proposer diagnostics.
        reason = "unsupported source: stop: " + case.stop
        fields = {"model", "request", "route", "status", "reason", "statement", "proposal", "replay",
                  "audit", "wall_s", "proof_cpu_s", "discovery_cpu_s"}
        require(all(a["status"] == "unverified" and a["statement"] == "-" and a.keys() <= fields
                    for a in attempts), "checked attempt on refusal")
        suffix = " (on the finite route); by the proposer: "
        require(attempts[-1]["reason"] == reason and isinstance(result["reason"], str)
                and (result["reason"] == reason or result["reason"].startswith(reason + suffix)), "wrong reader stop")
    else:
        stateless = case.expected == "stateless"
        exact(call["exit"], int(stateless), "wrong checked exit")
        statement = "AssumeStatementV11.Claim" if stateless else "SourceStatementV11.Claim"
        receipt = dict(statement=statement, request=target.request)
        if stateless:
            expected = dict(status="assumptions-refuted", assumptions=case.occurrences(), omitted=[],
                            failure={"false": 0})
        elif attempts[-1]["route"] == "proposed":
            # The fixture declares no invariants. Its induction proof uses the proposer's.
            receipt["invariants"] = "proposed"
            expected = dict(status="verified-full", engine="induction")
        else:
            require(attempts[-1]["route"] == "whole", "wrong state proof route")
            expected = dict(status="verified-full", engine="finite")
        exact(result, dict(expected, semantics="v1.1", receipt=receipt), "wrong checked claim")
        check_attempts(attempts, case.model, result)
    CORPUS["shaped"](result)


def validate(target: Target, calls: dict) -> None:
    require(calls.keys() == {"ordinary", "f0"}, "wrong calls")
    for mode, flags in (("ordinary", ORDINARY), ("f0", FLAGS)):
        call = calls[mode]
        require(call.keys() == {"command", "files", "source_assumptions", "exit", "report", "attempts"},
                "unexpected call evidence")
        exact(call["command"], [BIN, "check", target.entry, "--model", target.case.model, *flags], "wrong command")
        exact(call["files"], target.files, "stale graph")
        exact(call["source_assumptions"], target.case.occurrences(), "wrong source occurrence")
    ordinary(target.case, target.entry, calls["ordinary"])
    experimental(target, calls["f0"])


def collect() -> dict[str, tuple[Target, dict]]:
    require(digest(FIXTURE) == SOURCES[FIXTURE], "changed fixture")
    for path in (BIN, DUMP, FIXTURE):
        print("sha256", path, digest(path), flush=True)
    samples = {}
    with TemporaryDirectory() as tmp:
        for case in (Case("admitted_ok", "full"), ADMITTED, Case("alone_bad", "stateless")):
            log = Path(tmp) / case.model
            log.mkdir()
            samples[case.model] = observe(Path.cwd(), FIXTURE, case, log)
        for label, case, limit in [
            ("false_first", replace(ADMITTED, names=("positive", "fault")), 0),
            ("fault_first", Case("admitted_bad", "fault", ("fault", "positive"), stop="assumption 0 faults"), 0),
            ("init_fault", Case("admitted_bad", "init", ("yes",), stop="init faults"), 0),
            ("repeated", REPEATED, 0),
            ("changed_import", REPEATED, 1),
            ("shifted", replace(REPEATED, position=2), 0),
        ]:
            root = Path(tmp) / label
            root.mkdir()
            variant(root, case, limit)
            samples[label] = observe(root, "assumptions.spock", case, root)
    return samples


if __name__ == "__main__":
    for target, calls in collect().values():
        validate(target, calls)
    print("stateful assumption controls passed")
