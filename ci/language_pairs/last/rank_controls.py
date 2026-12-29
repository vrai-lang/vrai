"""Experimental projected rankings. A failed decrease is compatible with eventual success.

Set RANK_CONTROLS_JSON to the full source commit when running just rank-controls
and redirect stdout to a separate file for this run's diagnostic packet.
"""
from contextlib import nullcontext, redirect_stdout
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import uuid

from cases import BIN, CLI, DUMPS, FLAGS
from inventory import require
from rank_evidence import ENTRY, validate_rank_pair
from run import collect, digest, invoke
from validate import CORPUS, observation, unique

ORDINARY = ["--json", "--no-cache"]
ATTEMPT_FIELDS = ("model", "request", "status", "statement", "reason", "route")


def tool_digests(lean: Path) -> dict[str, str]:
    return {tool: digest(tool) for tool in [BIN, *DUMPS]} | {"lean": digest(lean)}


def validate_packet(text: str, revision: str, tools: dict[str, str]) -> dict:
    """Check a saved pair against separately supplied provenance and checkout sources."""
    packet = json.loads(text, object_pairs_hook=unique)
    require(packet.keys() == {"diagnostic", "revision", "run", "tools", "profiles", "flags", "ordinary", "cases"}
            and packet["diagnostic"] == "rank-controls", "wrong diagnostic")
    require(re.fullmatch("[0-9a-f]{40}", revision) and packet["revision"] == revision
            and re.fullmatch("[0-9a-f]{32}", packet["run"]), "wrong revision or run")
    require(packet["tools"] == tools and tools.keys() == {BIN, *DUMPS, "lean"}
            and all(re.fullmatch("[0-9a-f]{64}", h) for h in tools.values()), "wrong tool digests")
    require(packet["profiles"] == DUMPS and packet["flags"] == FLAGS and packet["ordinary"] == ORDINARY,
            "wrong profile or command flags")
    cases = packet["cases"]
    require(cases.keys() == {"decreasing", "constant_rank"}, "wrong ranking pair")
    for model, case in cases.items():
        require(case.keys() == {"command", "files", "lowered", "stock", "answer", "attempts"}, "wrong case")
        for attempt in case["attempts"]:
            require(attempt.keys() == {*ATTEMPT_FIELDS, "audit", "replay"}
                    and all(isinstance(attempt[k], str) for k in ATTEMPT_FIELDS)
                    and all(type(attempt[k]) is int and attempt[k] >= 0 for k in ("audit", "replay")),
                    "malformed attempt")
        observation(case, ENTRY, model)
    validate_rank_pair(cases["decreasing"], cases["constant_rank"])
    return packet


def projected(model: str, log: Path) -> dict:
    case = collect(ENTRY, model, log)
    observation(case, ENTRY, model)
    return case


def projected_pair(log: Path) -> dict:
    decreasing = projected("decreasing", log)
    constant = projected("constant_rank", log)
    validate_rank_pair(decreasing, constant)
    for case in (decreasing, constant):
        record = case["answer"][1]
        result = record["result"]
        print(record["model"], result["projected_rank"], result["scope"], flush=True)
    return {"decreasing": decreasing, "constant_rank": constant}


def controls() -> dict:
    # The CLI receipt identifies the obligation, but does not expose the path. Keep the
    # independent kernel controls on the very same program modulo the model name.
    source = Path(ENTRY).read_text()
    original = (CLI.parent / "v11/controls/ranking_eventually.spock").read_text()
    require(source == original.replace("model constant {", "model constant_rank {"), "kernel fixture drift")
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "attempts.jsonl"
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        cases = projected_pair(log)

        # Make the goal unreachable. The ordinary check must now refute the named property.
        missed = Path(tmp) / "missed.spock"
        missed.write_text(source.replace("self.n == 2", "self.n == 3"))
        code, stock = invoke([BIN, "check", str(missed), "--model", "constant_rank", *ORDINARY])
        require(code == 1 and stock["outcome"] == dict(kind="property", name="State::finishes")
                and stock["unchecked"] == [], stock)
        print("unreachable goal", stock["outcome"], flush=True)
    return cases


def main() -> None:
    revision = os.environ.get("RANK_CONTROLS_JSON")
    if revision is not None:
        require(re.fullmatch("[0-9a-f]{40}", revision), "RANK_CONTROLS_JSON requires a full commit SHA")
    check = CORPUS["check"]
    lean = check.compiler()
    tools = tool_digests(lean)
    with redirect_stdout(sys.stderr) if revision else nullcontext():
        for binary in [BIN, *DUMPS]:
            print(binary, tools[binary], flush=True)
        cases = controls()

        # The kernel independently checks reachability, rejects 0 -> 2 and proves still_live.
        # Python's redirect_stdout alone does not redirect the child process.
        subprocess.run(["just", "projected-controls", check.library(lean).parent, lean, Path(DUMPS[1]).resolve()],
                       cwd=CLI.parent / "v11_rank", check=True, stdout=sys.stderr if revision else None)
    if revision:
        packet = dict(diagnostic="rank-controls", revision=revision, run=uuid.uuid4().hex,
                      tools=tools, profiles=DUMPS, flags=FLAGS, ordinary=ORDINARY, cases=cases)
        text = json.dumps(packet, sort_keys=True, separators=(",", ":"), allow_nan=False)
        validate_packet(text, revision, tool_digests(lean))
        print(text, flush=True)


if __name__ == "__main__":
    main()
