"""Check that a generic call observes ghost state independently of visible state."""
from copy import deepcopy
import json
import os
from pathlib import Path
import subprocess
import tempfile

# The shared corpus contract uses assertions, including for receipt shape.
if not __debug__:
    raise SystemExit("ghost generic checks require assertions")

from cases import BIN, DUMPS, FLAGS
from expansion import fixture
from inventory import require
from receipt_checks import audited, exact
from run import digest, invoke
from validate import CORPUS

SOURCE = Path(fixture("ghost_generic/mixed"))
MODELS = ("mixed_ok", "mixed_bad")
READ = "first(self.#seen, false) < 2"
STEPS = [
    dict(action=None, args=[], state={"n": 0, "#seen": 0}),
    dict(action="State::jump", args=[], state={"n": 1, "#seen": 2}),
]


def lowering(entry: str) -> None:
    print(entry, digest(entry), flush=True)
    default, gate = DUMPS
    for tool, options, reason in ((default, [], "unsupported generic functions"), (gate, ["--inventory"], None)):
        code, graph = invoke([tool, *options, entry])
        print(tool, code, graph.get("error", graph.get("lowered")), flush=True)
        require(code == 0 and graph["entry"] == entry and "error" not in graph, "dump failed")
        require([f["path"] for f in graph["files"]] == [entry] and sorted(graph["models"]) == sorted(MODELS),
                "wrong source graph")
        exact(graph["lowered"], dict.fromkeys(MODELS, reason), "wrong lowering")
        if tool == gate:
            duties = [dict(model=m, invariant=["State::safe"], step_property=[], temporal=[],
                           refinement=[], fairness=0) for m in graph["models"]]
            exact(graph["inventory"], duties, "wrong invariant inventory")


def call(command: list[str], log: Path | None = None) -> tuple[int, dict]:
    env = os.environ.copy()
    if log is not None:
        env["SPOCK_SOURCE_COSTS"] = str(log)
    proc = subprocess.run(command, capture_output=True, text=True, env=env)
    # Keep the first refusal even if it has no JSON envelope or no audit.
    print(command, proc.returncode, proc.stdout, proc.stderr, flush=True)
    require(not proc.stderr, "CLI diagnostic")
    return proc.returncode, CORPUS["decode_record"](proc.stdout)


def validate(case: dict, model: str, broken: bool, request: str) -> None:
    code, record = case["answer"]
    result = record["result"]
    exact([code, record], [int(broken), dict(model=model, profile=CORPUS["PROFILE"], experimental=True,
                                            unsigned=True, result=result)], "wrong source response")
    require(result["receipt"]["request"] == request, "wrong request")
    parts = {k: result[k] for k in result.keys() & CORPUS["PARTS"].keys()}
    copy = dict(function="first", name="first<Int, Bool>")
    exact(parts, dict(generics=dict(copies=[copy], idle=[])), "wrong specialization")
    require(result["engine"] == "finite", "wrong engine")
    failure = dict(predicateFalse=dict(slot=0)) if broken else None
    audited(case, model, result, "ComposeStatementV11.Claim", {"spansC"} if broken else {"whole"}, failure)
    CORPUS["shaped"](result)


def collect(entry: str, model: str, broken: bool, log: Path) -> tuple[dict, str]:
    command = [BIN, "check", entry, "--model", model]
    code, stock = call(command + ["--json", "--no-cache"])
    outcome = dict(kind="invariant", name="State::safe") if broken else dict(kind="ok")
    exact([code, stock["spec"], stock["model"], stock["outcome"], stock["unchecked"]],
          [int(broken), entry, model, outcome, []], "wrong ordinary result")
    exact(stock["trace"], STEPS if broken else [], "wrong jump witness")
    require(stock.get("back_to") is None, "unexpected loop")
    if not broken:
        exact(stock["distinct"], 2, "expected both toggle states")

    # Bind to this invocation's independent attempt log, never to a digest taken from the receipt.
    log.touch(exist_ok=False)
    answer = call(command + FLAGS, log)
    attempts = [CORPUS["decode_record"](line) for line in log.read_text().splitlines()]
    for attempt in attempts:
        for stage in ("audit", "replay"):
            attempt[stage] = attempt.get(stage, {}).get("processes")
    print(json.dumps(attempts), flush=True)
    require(attempts, "no source attempts")
    request = attempts[-1]["request"]
    require(request != "0" * 64, "empty request")
    case = dict(answer=answer, attempts=attempts)
    validate(case, model, broken, request)
    return case, request


def controls(tmp: Path) -> None:
    source = SOURCE.read_text()
    require(source.count(READ) == 1, "expected a single ghost predicate")
    visible = tmp.relative_to(Path.cwd()) / SOURCE.name
    visible.write_text(source.replace(READ, "first(self.n, false) < 2"))
    lowering(str(SOURCE))
    lowering(str(visible))

    # As in last/probe.py, keep cold linker diagnostics out of the first CLI response.
    checker = CORPUS["check"]
    lean = checker.compiler()
    lib = checker.library(lean)
    for name in checker.DISCOVERY:
        checker.writer(lean, lib, name)

    _, good = collect(str(SOURCE), "mixed_ok", False, tmp / "ok.jsonl")
    bad, jump = collect(str(SOURCE), "mixed_bad", True, tmp / "bad.jsonl")
    _, replacement = collect(str(visible), "mixed_bad", False, tmp / "visible.jsonl")
    require(len({good, jump, replacement}) == 3, "reused request")

    def reject(changed: dict, reason: str) -> None:
        try:
            validate(changed, "mixed_bad", True, jump)
        except ValueError as error:
            if str(error) != reason:
                raise
        else:
            raise ValueError(f"accepted {reason}")

    changed = deepcopy(bad)
    changed["answer"][1]["result"]["generics"]["copies"][0]["name"] = "first<Bool, Int>"
    reject(changed, "wrong specialization")
    changed = deepcopy(bad)
    changed["answer"][1]["result"]["receipt"]["request"] = replacement
    for attempt in changed["attempts"]:
        attempt["request"] = replacement
    reject(changed, "wrong request")
    changed = deepcopy(bad)
    changed["attempts"][-1]["audit"] = None
    reject(changed, "audit mismatch")
    changed = deepcopy(bad)
    changed["answer"][1]["result"]["failure"]["predicateFalse"]["slot"] = False
    reject(changed, "wrong failure")
    print("Passed 3 ordinary and audited results, rejected wrong copy, exchanged request, missing audit and bool slot")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=Path.cwd()) as directory:
        controls(Path(directory))
