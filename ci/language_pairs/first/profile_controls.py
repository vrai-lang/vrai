"""Compare default refusals with gate diagnostics, without registering matrix rows.

Set PROFILE_CONTROLS_JSON to the full checkout SHA for a pinned export from
just profile-controls. With it unset, retain the original diagnostic packet.
"""
from contextlib import redirect_stdout
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import uuid

from cases import BIN, DUMPS, FLAGS
from expansion import files, fixture
from inventory import require
from receipt_checks import audited, exact, proof_routes
import run
from validate import CORPUS, unique

PAIRS = {"inferred_call": "first<Int, Bool>", "explicit_path": "identity<Int>", "ghost": None}
REFUSALS = {"guard_match": "unsupported action match guards", "pattern": "unsupported predicate patterns"}
ORDINARY = ["--json", "--no-cache"]
ATTEMPT_FIELDS = ("model", "request", "status", "statement", "reason", "route")


def tool_digests(lean: Path | None = None) -> dict[str, str]:
    tools = {tool: run.digest(tool) for tool in [BIN, *DUMPS]}
    if lean is not None:
        tools["lean"] = run.digest(lean)
    return tools


def source_graph() -> dict[str, dict[str, str]]:
    entries = (fixture("first/" + stem) for stem in (*PAIRS, *REFUSALS))
    return {entry: {path: run.digest(path) for path in files(entry)} for entry in entries}


def hex_pin(value: object, size: int) -> bool:
    return (isinstance(value, str) and len(value) == size and value != "0" * size
            and re.fullmatch("[0-9a-f]+", value) is not None)


def models(stem: str) -> tuple[str, str]:
    return stem + "_ok", stem + "_bad"


def check(case: dict, entry: str, broken: bool, copy: str | None) -> None:
    """The matrix envelope requires default acceptance. Keep both actual lowerings here."""
    model = Path(entry).stem + ("_bad" if broken else "_ok")
    require(case["command"] == [BIN, "check", entry, "--model", model], "wrong command")
    require(case["files"] == {p: run.digest(p) for p in files(entry)}, "stale source")
    refusal = "unsupported generic functions" if copy else "unsupported ghost fields"
    require(case["lowered"] == [refusal, None], "wrong default/gate lowering")

    require(isinstance(case["stock"], list) and isinstance(case["answer"], list), "wrong result type")
    code, stock = case["stock"]
    require(stock.keys() - {"back_to"} == {"outcome", "unchecked", "trace"}, "wrong ordinary fields")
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
    require(isinstance(case["attempts"], list), "wrong attempt log")
    for attempt in case["attempts"]:
        require(attempt.keys() == {*ATTEMPT_FIELDS, "audit", "replay"}
                and all(isinstance(attempt[k], str) for k in ATTEMPT_FIELDS)
                and all(type(attempt[k]) is int and attempt[k] >= 0 for k in ("audit", "replay")),
                "malformed attempt")
    audited(case, model, result, statement, routes, failure)


def validate_packet(text: str, tools: dict[str, str], *, revision: str | None = None) -> dict:
    """Recheck the original packet, or require the pinned format with an independent revision."""
    packet = json.loads(text, object_pairs_hook=unique)
    fields = {"diagnostic", "tools", "profiles", "flags", "ordinary", "cases", "refusals"}
    binaries = {BIN, *DUMPS}
    require(isinstance(packet, dict) and packet.get("diagnostic") == "profile-controls", "wrong diagnostic")
    if revision is not None:
        fields.update(("revision", "run", "source"))
        binaries.add("lean")
        require(hex_pin(revision, 40) and packet.get("revision") == revision, "wrong revision")
        require(hex_pin(packet.get("run"), 32), "wrong collection run")
        require(packet.get("source") == source_graph(), "wrong source graph")
    require(packet.keys() == fields, "wrong diagnostic fields")
    require(isinstance(tools, dict) and packet["tools"] == tools and tools.keys() == binaries
            and all(hex_pin(h, 64) for h in tools.values()), "wrong tool digests")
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
            require(hex_pin(request, 64), "wrong request digest")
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
    revision = os.environ.get("PROFILE_CONTROLS_JSON")
    export = {}
    if revision is not None:
        require(hex_pin(revision, 40), "export requires a full revision")
        export = dict(revision=revision, run=uuid.uuid4().hex, source=source_graph())
    # As in last/probe.py, link the model-independent writers before the first
    # certificate request. Any stderr from the checker itself remains fatal.
    checker = CORPUS["check"]
    lean = checker.compiler()
    tools = tool_digests(lean if revision is not None else None)
    with redirect_stdout(sys.stderr):
        lib = checker.library(lean)
        for name in checker.DISCOVERY:
            checker.writer(lean, lib, name)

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
                  cases=cases, refusals={stem: refused(stem) for stem in REFUSALS}, **export)
    text = json.dumps(packet, sort_keys=True, separators=(",", ":"), allow_nan=False)
    current = tool_digests(checker.compiler() if revision is not None else None)
    validate_packet(text, current, revision=revision)
    print(text, flush=True)


if __name__ == "__main__":
    controls()
