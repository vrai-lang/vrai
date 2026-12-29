"""Compare default refusals with gate diagnostics, without registering matrix rows."""
from contextlib import redirect_stdout
import json
import os
from pathlib import Path
import re
import sys
import tempfile

from cases import BIN, DUMPS, FLAGS
from expansion import files, fixture
from inventory import require
from receipt_checks import audited, exact, proof_routes
import run
from validate import CORPUS, unique

PAIRS = {"inferred_call": "first<Int, Bool>", "explicit_path": "identity<Int>", "ghost": None}
REFUSALS = {"guard_match": "unsupported action match guards", "pattern": "unsupported predicate patterns"}
ORDINARY = ["--json", "--no-cache"]


def tool_digests() -> dict[str, str]:
    return {tool: run.digest(tool) for tool in [BIN, *DUMPS]}


def models(stem: str) -> tuple[str, str]:
    return stem + "_ok", stem + "_bad"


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


def validate_packet(text: str, tools: dict[str, str]) -> dict:
    """Recheck saved JSON against checkout sources and independently supplied tool hashes."""
    packet = json.loads(text, object_pairs_hook=unique)
    require(packet.keys() == {"diagnostic", "tools", "profiles", "flags", "ordinary", "cases", "refusals"}
            and packet["diagnostic"] == "profile-controls", "wrong diagnostic")
    require(packet["tools"] == tools and tools.keys() == {BIN, *DUMPS}
            and all(re.fullmatch("[0-9a-f]{64}", h) for h in tools.values()), "wrong tool digests")
    require(packet["profiles"] == DUMPS and packet["flags"] == FLAGS and packet["ordinary"] == ORDINARY,
            "wrong profile or command flags")

    cases = packet["cases"]
    require(cases.keys() == {model for stem in PAIRS for model in models(stem)}, "missing or unexpected model")
    requests = set()
    for stem, copy in PAIRS.items():
        for model in models(stem):
            case = cases[model]
            require(case.keys() == {"command", "files", "lowered", "stock", "answer", "attempts"}, "wrong case")
            check(case, fixture("first/" + stem), model.endswith("_bad"), copy)
            request = case["attempts"][-1]["request"]
            require(request not in requests, "reused request across models")
            requests.add(request)

    require(packet["refusals"].keys() == REFUSALS.keys(), "missing or unexpected refusal")
    for stem, reason in REFUSALS.items():
        sources = {p: run.digest(p) for p in files(fixture("first/" + stem))}
        lowered = [dict.fromkeys(models(stem), reason) for _ in DUMPS]
        exact(packet["refusals"][stem], dict(files=sources, lowered=lowered), "wrong refusal")
    return packet


def refused(stem: str) -> dict:
    # collect requires a successful gate lowering. These never reach the checker.
    entry = fixture("first/" + stem)
    lowered = []
    for tool in DUMPS:
        code, graph = run.invoke([tool, entry])
        require(type(code) is int and code == 0 and graph["entry"] == entry and "error" not in graph,
                "wrong dumper response")
        require([f["path"] for f in graph["files"]] == files(entry), "wrong source graph")
        require(sorted(graph["models"]) == sorted(models(stem)), "wrong refusal models")
        lowered.append(graph["lowered"])
    return dict(files={p: run.digest(p) for p in files(entry)}, lowered=lowered)


def controls() -> None:
    tools = tool_digests()
    with tempfile.TemporaryDirectory() as tmp:
        # collect clears this private log before every certificate request.
        log = Path(tmp) / "attempts.jsonl"
        previous = os.environ.get("SPOCK_SOURCE_COSTS")
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        try:
            # The shared collector prints progress. Reserve stdout for the complete packet.
            with redirect_stdout(sys.stderr):
                cases = {model: run.collect(fixture("first/" + stem), model, log)
                         for stem in PAIRS for model in models(stem)}
        finally:
            if previous is None:
                del os.environ["SPOCK_SOURCE_COSTS"]
            else:
                os.environ["SPOCK_SOURCE_COSTS"] = previous
    packet = dict(diagnostic="profile-controls", tools=tools, profiles=DUMPS, flags=FLAGS, ordinary=ORDINARY,
                  cases=cases, refusals={stem: refused(stem) for stem in REFUSALS})
    text = json.dumps(packet, sort_keys=True, separators=(",", ":"), allow_nan=False)
    validate_packet(text, tool_digests())
    print(text, flush=True)


if __name__ == "__main__":
    controls()
