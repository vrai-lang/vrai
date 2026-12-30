"""Experimental recurrence controls only. No symmetry.property coverage credit."""
import sys

if not __debug__:
    sys.exit("corpus checks require assertions")

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from cases import BIN, DUMPS, FLAGS
from grade_evidence import ORDINARY, exact
from inventory import require
from probe_attempts import check_attempts
from run import digest
from validate import CORPUS

ENTRY = "ci/language_pairs/first/symmetric.spock"
SOURCE = "bc1402b859629cf9bf5b3eeadfef071d2352921e4e0fffb374c1ad431cd7174a"
SINGLE, ACCUMULATE = "symmetric_ok", "symmetric_bad"
MODELS = (SINGLE, ACCUMULATE)
REFUSAL = ("the engine doesn't check liveness under symmetry yet: checking it on the "
           "classes of states can miss violations under fairness (RFD0007)")
DUMP = DUMPS[1]


def sources() -> dict[str, bytes]:
    original = Path(ENTRY).read_bytes()
    require(sha256(original).hexdigest() == SOURCE, "changed symmetric fixture")
    declaration = b"    symmetry = [Node];\n"
    require(original.count(declaration) == 1, "expected one symmetry declaration")
    return dict(original=original, control=original.replace(declaration, b"", 1))


def control_graph(root: Path) -> dict:
    expected = sources()["control"]
    require((root / ENTRY).read_bytes() == expected, "changed control before parsing")
    raw = subprocess.check_output([Path(DUMP).resolve(), "--inventory", ENTRY], cwd=root)
    require((root / ENTRY).read_bytes() == expected, "changed control during parsing")
    graph = CORPUS["decode_record"](raw)
    require(graph.get("entry") == ENTRY and graph.get("lowered") == dict.fromkeys(MODELS),
            graph.get("error", "wrong control models"))
    exact([file["path"] for file in graph["files"]], [ENTRY], "wrong source graph")
    duties = [dict(model=m, invariant=[], step_property=[], temporal=["State::safe"],
                   refinement=[], fairness=0) for m in sorted(MODELS)]
    exact(sorted(graph.pop("inventory"), key=lambda row: row["model"]), duties, "wrong control duties")
    # The installed command passes the parser graph without lowering results.
    return dict(graph, lowered={})


def request_digests(graph: dict, model: str, states: list[dict]) -> set[str]:
    """Reconstruct the finite request independently. Never supply it to the checker."""
    # Node and State have declaration indices 0 and 1. The search retains
    # breadth-first layers, with no required order between the two singletons.
    def node(*indices: int) -> dict:
        return {"Struct": [1, [{"Set": [{"Atom": [0, i]} for i in indices]}]]}

    answers = dict(answers=["holds"])
    if model == ACCUMULATE:
        answers = dict(answers=["fails"], lasso=dict(index=0, states=states, back=None))
    hashes = set()
    for i, j in ((0, 1), (1, 0)):
        nodes = [node(), node(i), node(j)]
        if model == ACCUMULATE:
            nodes.append(node(0, 1))
        engine = dict(certificate=dict(constrained=False, nodes=nodes), temporal=answers)
        request = dict(graph=graph, model=model, engine=engine, consent=True, limit=10_000, hint=None)
        raw = json.dumps(request, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
        hashes.add(sha256(raw.encode()).hexdigest())
    return hashes


def ordinary(report: dict, model: str, original: bool) -> list[dict]:
    require(report["spec"] == ENTRY and report["model"] == model, "wrong ordinary target")
    passed = not original and model == SINGLE
    exact([report["expected"], report["passed"], report["expectation_matched"]],
          ["ok", passed, passed], "wrong ordinary assessment")
    fields = {"spec", "model", "version", "expected", "passed", "expectation_matched", "seconds",
              "outcome", "trace", "unchecked", "distinct", "depth", "generated", "warnings"}
    if not original:
        fields.update(("distinct_by_depth", "seen_set"))
        if model == ACCUMULATE:
            fields.add("back_to")
    require(report.keys() == fields, "unexpected ordinary fields or missing loop")
    outcome = report["outcome"]
    if original:
        exact(outcome, dict(kind="error", cause="internal", message=REFUSAL, location=outcome.get("location")),
              "wrong symmetry refusal")
        exact([report[k] for k in ("distinct", "generated", "depth", "trace", "unchecked")],
              [0, 0, 0, [], ["State::safe"]], "unexpected evidence on refusal")
        return []

    # single replaces the set with either singleton. accumulate can additionally
    # reach both atoms, then choose either again. No later state is small.
    exact(report["unchecked"], [], "unchecked recurrence")
    layers = [1, 3] if passed else [1, 3, 4]
    exact([report["distinct"], report["distinct_by_depth"]], [layers[-1], layers], "wrong reachable states")
    require(report["seen_set"] in ("plain", "packed"), "unexpected state reduction")
    if passed:
        exact([outcome, report["trace"]], [dict(kind="ok"), []], "wrong single result")
        return []
    exact(outcome, dict(kind="property", name="State::safe"), "wrong recurrence failure")
    trace = report["trace"]
    require(len(trace) == 3 and trace[1]["state"]["seen"] in (["a"], ["b"]), "wrong singleton")
    states = [dict(seen=[]), dict(seen=trace[1]["state"]["seen"]), dict(seen=["a", "b"])]
    exact(trace, [dict(action="State::accumulate" if i else None, args=[], state=s)
                  for i, s in enumerate(states)], "illegal accumulation")
    exact(report["back_to"], 2, "wrong ordinary loop")
    return states


def experimental(call: dict, graph: dict, model: str, original: bool, states: list[dict]) -> None:
    report, attempts = call["report"], call["attempts"]
    result = report["result"]
    exact(report, dict(experimental=True, unsigned=True, profile=CORPUS["PROFILE"], model=model,
                       result=result), "wrong experimental envelope")
    if original:
        exact([call["exit"], result, attempts],
              [15, dict(status="unverified", reason="engine refused: " + REFUSAL, scope=None), []],
              "expected symmetry refusal without proof")
    else:
        if result["status"] in ("unverified", "verified-projected"):
            first = next((a["reason"] for a in attempts if a.get("reason") not in (None, "-")),
                         result.get("reason", result.get("scope")))
            raise ValueError(f"{model} recurrence not certified: {first}")
        broken = model == ACCUMULATE
        exact(call["exit"], int(broken), "wrong experimental exit")
        request = result.get("receipt", {}).get("request")
        require(isinstance(request, str) and request in request_digests(graph, model, states),
                "stale control request")
        # Node, init, next, properties. Inheritance replaces next in place.
        at = dict(position=3, index=0)
        temporal = dict(request=request, properties=[dict(**at, standing="selected", open=False)])
        expected = dict(status="refuted" if broken else "verified-full", engine="finite", semantics="v1.1",
                        receipt=dict(statement="TemporalStatementV11.Claim", request=request), temporal=temporal)
        if broken:
            temporal["lasso"] = dict(states=states, back=None)
            expected.update(states=3, failure=dict(propertyFalse=at),
                            scope=dict(omitted=[], pending=[], constraints=[]))
        exact(result, expected, "wrong temporal claim, scope or loop")
        check_attempts(attempts, model, result)
        final = attempts[-1]
        require(final["route"] == ("lasso" if broken else "whole") and final["reason"] == "-"
                and "omitted" not in final, "wrong selected audit")
    CORPUS["shaped"](result)


def validate(graph: dict, cases: dict) -> None:
    inputs = sources()
    require(cases.keys() == inputs.keys(), "missing side of pair")
    for side, source in inputs.items():
        original = side == "original"
        require(cases[side].keys() == set(MODELS), "wrong model pair")
        for model in MODELS:
            calls = cases[side][model]
            require(calls.keys() == {"ordinary", "experimental"}, "wrong calls")
            for mode, flags in (("ordinary", ORDINARY), ("experimental", FLAGS)):
                call = calls[mode]
                require(call.keys() == {"command", "source", "report", "exit", "attempts"}, "wrong call fields")
                exact(call["command"], [BIN, "check", ENTRY, "--model", model, *flags], "wrong invocation")
                exact(call["source"], sha256(source).hexdigest(), "stale source")
            stock = calls["ordinary"]
            exact([stock["exit"], stock["attempts"]], [150 if original else int(model == ACCUMULATE), []],
                  "wrong ordinary exit or attempts")
            states = ordinary(stock["report"], model, original)
            experimental(calls["experimental"], graph, model, original, states)


def observe(root: Path, model: str, log: Path, flags: list[str]) -> dict:
    command = [BIN, "check", ENTRY, "--model", model, *flags]
    source = digest(root / ENTRY)
    log.touch(exist_ok=False)
    proc = subprocess.run([Path(BIN).resolve(), *command[1:]], cwd=root, capture_output=True,
                          env=dict(os.environ, SPOCK_SOURCE_COSTS=str(log)))
    raw = log.read_bytes()
    print(log.name, command, "exit", proc.returncode, proc.stdout.decode(), proc.stderr.decode(),
          raw.decode(), flush=True)
    require(digest(root / ENTRY) == source, "source changed during check")
    return dict(command=command, source=source, exit=proc.returncode,
                report=CORPUS["decode_record"](proc.stdout),
                attempts=[CORPUS["decode_record"](line) for line in raw.splitlines()])


def collect() -> tuple[dict, dict]:
    for path in (BIN, DUMP, ENTRY):
        print("sha256", path, digest(path), flush=True)
    cases = {}
    with TemporaryDirectory() as tmp:
        control = Path(tmp).resolve()
        path = control / ENTRY
        path.parent.mkdir(parents=True)
        path.write_bytes(sources()["control"])
        print("sha256 control", digest(path), flush=True)
        for side, root in (("original", Path.cwd()), ("control", control)):
            cases[side] = {}
            for model in MODELS:
                cases[side][model] = {
                    mode: observe(root, model, control / f"{side}-{model}-{mode}.jsonl", flags)
                    for mode, flags in (("ordinary", ORDINARY), ("experimental", FLAGS))
                }
        graph = control_graph(control)
        print("control graph", json.dumps(graph, separators=(",", ":")), flush=True)
    return graph, cases


if __name__ == "__main__":
    validate(*collect())
    print("Symmetric recurrence refused. Unreduced controls verified and refuted. Zero symmetry.property credit.")
