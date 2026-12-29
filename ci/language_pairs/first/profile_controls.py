"""Compare default refusals with gate diagnostics, without registering matrix rows."""
import os
from pathlib import Path
import tempfile

from cases import BIN, DUMPS
from expansion import files, fixture
from inventory import require
from receipt_checks import audited, exact, proof_routes
import run
from validate import CORPUS


def check(case: dict, entry: str, broken: bool, copy: str | None) -> None:
    """The matrix envelope requires default acceptance. Keep both actual lowerings here."""
    model = Path(entry).stem + ("_bad" if broken else "_ok")
    require(case["command"] == [BIN, "check", entry, "--model", model], "wrong command")
    require(case["files"] == {p: run.digest(p) for p in files(entry)}, "stale source")
    refusal = "unsupported generic functions" if copy else "unsupported ghost fields"
    require(case["lowered"] == [refusal, None], "wrong default/gate lowering")

    code, stock = case["stock"]
    outcome = dict(kind="invariant", name="State::safe") if broken else dict(kind="ok")
    exact([code, stock["outcome"], stock["unchecked"]], [int(broken), outcome, []], "wrong ordinary verdict")
    trace = []
    if broken:
        for action, n in ((None, 0), ("State::jump", 2)):
            state = {"n": n} if copy else {"n": n, "#seen": n}
            trace.append(dict(action=action, args=[], state=state))
    exact(stock["trace"], trace, "wrong ordinary trace")
    require(stock.get("back_to") is None, "unexpected loop")

    code, record = case["answer"]
    result = record["result"]
    require(record == dict(model=model, profile=CORPUS["PROFILE"], experimental=True, unsigned=True,
                           result=result), "wrong envelope")
    require(type(code) is int and code == int(broken), "wrong experimental exit")
    CORPUS["shaped"](result)
    parts = {k: result[k] for k in result.keys() & CORPUS["PARTS"].keys()}
    if copy:
        instance = dict(function=copy.split("<")[0], name=copy)
        exact(parts, dict(generics=dict(copies=[instance], idle=[])), "wrong specialization")
        require(result["engine"] == "finite", "wrong composition engine")
        statement = "ComposeStatementV11.Claim"
        routes = {"spansC"} if broken else {"whole"}
    else:
        require(not parts, "unexpected invariant evidence")
        statement = "SourceStatementV11.Claim"
        routes = {"spans"} if broken else proof_routes(result)
    failure = dict(predicateFalse=dict(slot=0)) if broken else None
    audited(case, model, result, statement, routes, failure)


def paired(stem: str, log: Path, requests: set[str], copy: str | None = None) -> None:
    entry = fixture("first/" + stem)
    for suffix in ("_ok", "_bad"):
        model = stem + suffix
        case = run.collect(entry, model, log)
        check(case, entry, suffix == "_bad", copy)
        final = case["attempts"][-1]
        require(final["request"] not in requests, "reused request across models")
        requests.add(final["request"])
        print(model, case["files"], final, flush=True)


def refused(stem: str, reason: str) -> None:
    # collect requires a successful gate lowering. These never reach the checker.
    entry = fixture("first/" + stem)
    models = [stem + "_ok", stem + "_bad"]
    for tool in DUMPS:
        code, graph = run.invoke([tool, entry])
        require(type(code) is int and code == 0 and graph["entry"] == entry and "error" not in graph,
                "wrong dumper response")
        require([f["path"] for f in graph["files"]] == files(entry), "wrong source graph")
        require(sorted(graph["models"]) == sorted(models) and graph["lowered"] == dict.fromkeys(models, reason),
                "wrong refusal")
        print(tool, entry, run.digest(entry), graph["lowered"], flush=True)


def controls() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        # collect clears this private log before every certificate request.
        log = Path(tmp) / "attempts.jsonl"
        previous = os.environ.get("SPOCK_SOURCE_COSTS")
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        requests: set[str] = set()
        try:
            paired("inferred_call", log, requests, "first<Int, Bool>")
            paired("explicit_path", log, requests, "identity<Int>")
            paired("ghost", log, requests)
        finally:
            if previous is None:
                del os.environ["SPOCK_SOURCE_COSTS"]
            else:
                os.environ["SPOCK_SOURCE_COSTS"] = previous
    refused("guard_match", "unsupported action match guards")
    refused("pattern", "unsupported predicate patterns")


if __name__ == "__main__":
    for tool in [BIN, *DUMPS]:
        print(tool, run.digest(tool), flush=True)
    controls()
