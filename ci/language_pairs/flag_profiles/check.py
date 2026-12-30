"""Experimental opt-in pairs. Tool names are relative to a fresh build directory.

validate_packet checks one packet against independently recorded revision and tool
pins. The caller checks the run ID and the digest of the exact bytes including LF.
Neither a refusal nor an opt-in result changes the default language matrix.
"""
from contextlib import redirect_stdout
from copy import deepcopy
from hashlib import sha256
from itertools import pairwise
import json
from math import isfinite
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic
import traceback
import uuid

if not __debug__:
    raise SystemExit("flag profile checks require assertions")

ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / path) for path in (
    "ci/language_coverage", "formal/experimental/f0/frontend/v11/controls/action_guards")]
try:
    import guard_pair
    from guard_pair import digest, exact
    from inventory import require
    from probe_attempts import check_attempts
finally:
    del sys.path[:2]

GUARD, PATTERN = "guard_match", "pattern"
IDS = {GUARD: "flag.experimental-action-guards", PATTERN: "flag.experimental-predicate-patterns"}
SOURCES = {GUARD: guard_pair.SOURCE, PATTERN: "16bc167d48cef4047f18718c5fa598be0ddab78499d4bc07706a9f3996ce52a2"}
REFUSALS = {GUARD: guard_pair.REFUSAL, PATTERN: "unsupported predicate patterns"}
GATE = ["experimental-ghost-carriers", "experimental-generic-functions", "experimental-struct-lets"]
DEFAULTS = {"stock/release": [], "stock/gate": ["experimental-source-certificate", *GATE]}
# The action flag belongs to spock_types. It is intentionally absent from the CLI envelope.
FEATURES = {
    GUARD: ["spock-cli/experimental-source-certificate", "spock_types/experimental-action-guards"],
    PATTERN: ["spock-cli/experimental-source-certificate", "spock-cli/experimental-generic-functions",
              "spock-cli/experimental-struct-lets", "spock-cli/experimental-predicate-patterns"],
}
ORDINARY = ["--json", "--no-cache"]
FLAGS = ["--experimental-source-certificate"]
DUMP = "/examples/surface_ast_dump"


def entry(stem: str) -> str:
    return f"ci/language_pairs/first/{stem}.spock"


def models(stem: str) -> tuple[str, str]:
    return stem + "_ok", stem + "_bad"


def profiles(stem: str) -> dict[str, list[str]]:
    return DEFAULTS | {stem + "/gate": FEATURES[stem]}


def tool_names(stem: str) -> list[str]:
    return [name + DUMP for name in profiles(stem)] + [stem + "/gate/spock", "lean"]


def encode(value: dict) -> str:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def decode(raw: str | bytes) -> dict:
    def unique(fields: list) -> dict:
        obj = dict(fields)
        require(len(obj) == len(fields), "duplicate JSON key")
        return obj

    def finite(token: str) -> float:
        number = float(token)
        require(isfinite(number), "nonfinite JSON number")
        return number

    value = json.loads(raw, object_pairs_hook=unique, parse_constant=finite, parse_float=finite)
    require(isinstance(value, dict), "expected JSON object")
    return value


def pinned(value: str, length: int) -> bool:
    return (isinstance(value, str) and len(value) == length and value != "0" * length
            and re.fullmatch("[0-9a-f]+", value) is not None)


def check_lowering(report: dict, name: str, stem: str) -> None:
    names = sorted(models(stem))
    accepted = name == stem + "/gate"
    inventory = []
    if accepted:
        for model in names:
            row = dict(model=model, invariant=[], temporal=[], step_property=[], refinement=[], fairness=0)
            row["invariant" if stem == GUARD else "temporal"] = ["State::safe"]
            inventory.append(row)
    exact(report, dict(command=[name + DUMP, "--inventory", entry(stem)], exit=0,
                       files={entry(stem): SOURCES[stem]}, models=names, inventory=inventory,
                       lowered=dict.fromkeys(names, None if accepted else REFUSALS[stem])), "wrong lowering")


def pattern(case: dict, model: str, bad: bool) -> str:
    stock, record = case["stock"][1], case["answer"][1]
    trace = [dict(action=None, args=[], state=dict(n=0)), dict(action="State::jump", args=[], state=dict(n=2))]
    exact(stock["trace"], trace if bad else [], "ordinary trace")
    result = record["result"]
    exact(record, dict(model=model, experimental=True, unsigned=True, result=result,
                       profile=[*GATE, "experimental-predicate-patterns"]), "certificate envelope")
    attempts = case["attempts"]
    check_attempts(attempts, model, result)
    request = result["receipt"]["request"]
    require(pinned(request, 64), "invalid request")
    at = dict(position=2, index=0)
    temporal = dict(request=request, properties=[dict(**at, standing="selected", open=False)])
    expected = dict(status="refuted" if bad else "verified-full", engine="finite", semantics="v1.1",
                    receipt=dict(statement="TemporalStatementV11.Claim", request=request), temporal=temporal)
    if bad:
        # The last state can loop to the start or stutter forever.
        back = result["temporal"]["lasso"]["back"]
        temporal["lasso"] = dict(states=[dict(n=0), dict(n=2)], back=None if back is None else 0)
        expected.update(states=2, failure=dict(propertyFalse=at), scope=dict(constraints=[], omitted=[], pending=[]))
    exact(result, expected, "temporal claim")
    require(attempts[-1]["route"] == ("lasso" if bad else "whole") and attempts[-1]["reason"] == "-",
            "wrong final route")
    return request


def guard_case(case: dict) -> dict:
    stock, answer = case["stock"], case["answer"]
    return dict(source=case["files"][guard_pair.ENTRY], stock=stock[1], answer=answer[1],
                attempts=case["attempts"], exits=[stock[0], answer[0]])


def check_search(stock: dict, reachable: int) -> None:
    model = stock["model"]
    distinct = stock.get("distinct")
    require(type(distinct) is int and distinct == reachable, f"{model}: wrong reachable states")
    if "generated" in stock:
        generated = stock["generated"]
        require(type(generated) is int and generated >= distinct, f"{model}: invalid ordinary generated count")
    # Each new BFS level adds a state. A failure can count it before the level finishes.
    depth = stock.get("depth", distinct)
    require(type(depth) is int and 0 < depth <= distinct, f"{model}: invalid ordinary depth")
    counts = stock.get("distinct_by_depth", [])
    require(isinstance(counts, list) and len(counts) <= depth
            and all(type(n) is int and 0 < n <= distinct for n in counts)
            and all(earlier <= later for earlier, later in pairwise(counts)),
            f"{model}: invalid ordinary distinct_by_depth")


def check_case(case: dict, stem: str, model: str, bad: bool) -> str:
    require(case.keys() == {"command", "files", "stock", "answer", "attempts"}, "wrong case")
    exact(case["command"], [stem + "/gate/spock", "check", entry(stem), "--model", model], "wrong command")
    exact(case["files"], {entry(stem): SOURCES[stem]}, "stale source")
    code, stock = case["stock"]
    status, answer = case["answer"]
    require(stock["model"] == model and stock["spec"] == entry(stem), "wrong ordinary target")
    exact(stock["unchecked"], [], "unchecked duty")
    require(not {"back_to", "back_step", "trace_kind", "witnesses"} & stock.keys(), "unexpected ordinary witness")
    require("test_grade" not in stock, f"{model}: unexpected ordinary test_grade")
    require(stock["expected"] == "ok" and stock["passed"] is (not bad)
            and stock["expectation_matched"] is (not bad), "wrong ordinary assessment")
    # Both toggles reach {0, 1}. The guard jump reaches {0, 1, 2}, the pattern jump {0, 2}.
    check_search(stock, 3 if stem == GUARD and bad else 2)
    exact(stock["outcome"], dict(kind="invariant", name="State::safe") if bad else dict(kind="ok"),
          "ordinary outcome")
    require(answer["result"]["status"] != "unverified", f"{model} unverified: {answer['result'].get('reason')}")
    exact([code, status], [int(bad), int(bad)], "wrong exits")
    request = guard_pair.check(guard_case(case), model) if stem == GUARD else pattern(case, model, bad)
    require("omitted" not in case["attempts"][-1], "omitted final duty")
    return request


def validate_packet(text: str, revision: str, tools: dict[str, str]) -> dict:
    packet = decode(text)
    require(packet.keys() == {"diagnostic", "id", "revision", "run", "tools", "features", "ordinary", "flags",
                              "lowering", "isolation", "cases"} and packet["diagnostic"] == "flag-profiles",
            "wrong diagnostic")
    require(pinned(revision, 40) and packet["revision"] == revision and pinned(packet["run"], 32),
            "wrong revision or run")
    require(packet["id"] in IDS.values(), "wrong extension")
    stem, other = (GUARD, PATTERN) if packet["id"] == IDS[GUARD] else (PATTERN, GUARD)
    require(tools.keys() == set(tool_names(stem))
            and tools == packet["tools"] and all(pinned(h, 64) for h in tools.values()), "wrong tool digests")
    exact(packet["features"], profiles(stem), "wrong feature set")
    exact([packet["ordinary"], packet["flags"]], [ORDINARY, FLAGS], "wrong command flags")
    for fixture in (stem, other):
        require(digest(ROOT / entry(fixture)) == SOURCES[fixture], "changed fixture")
    require(packet["lowering"].keys() == profiles(stem).keys(), "wrong profiles")
    for name, report in packet["lowering"].items():
        check_lowering(report, name, stem)
    check_lowering(packet["isolation"], stem + "/gate", other)
    cases = packet["cases"]
    good, bad = models(stem)
    require(cases.keys() == {good, bad}, "wrong models")
    positive = check_case(cases[good], stem, good, False)
    negative = check_case(cases[bad], stem, bad, True)
    require(positive != negative, "reused request")
    return packet


def build(root: Path, name: str, features: list[str]) -> None:
    target, profile = name.split("/")
    command = ["cargo", "build", "--locked", "--profile", profile, "--target-dir", str(root / target),
               "-p", "spock_types", "--example", "surface_ast_dump"]
    if target != "stock":
        command += ["-p", "spock-cli", "--bin", "spock"]
    if features:
        command += ["--features", ",".join(features)]
    start = monotonic()
    print(*command, file=sys.stderr, flush=True)
    proc = subprocess.run(command, cwd=ROOT / "spock", stdout=sys.stderr)
    print(name, "build exit", proc.returncode, f"{monotonic() - start:.3f}s", file=sys.stderr, flush=True)
    proc.check_returncode()


def invoke(root: Path, command: list[str], env: dict[str, str]) -> list:
    start = monotonic()
    timeout = 2400 if command[-1] == FLAGS[0] else 90
    proc = subprocess.run([root / command[0], *command[1:]], env=env, cwd=ROOT, capture_output=True, timeout=timeout)
    print(*command, "exit", proc.returncode, f"{monotonic() - start:.3f}s", file=sys.stderr, flush=True)
    if proc.stderr:
        # A cold check can link Lean writers. Escape diagnostics so they cannot
        # introduce a standalone PINS record in the collection log.
        print("stderr", repr(proc.stderr), file=sys.stderr, flush=True)
        require(command[1] == "check", proc.stderr)
    if proc.returncode not in (0, 1) or command[1] == "check":
        print(proc.stdout.decode(), end="", file=sys.stderr, flush=True)
    require(proc.returncode in (0, 1), f"unexpected exit {proc.returncode}")
    return [proc.returncode, decode(proc.stdout)]


def lowering(root: Path, name: str, stem: str, env: dict[str, str]) -> dict:
    command = [name + DUMP, "--inventory", entry(stem)]
    code, graph = invoke(root, command, env)
    require("error" not in graph and graph["entry"] == entry(stem), graph.get("error", "wrong entry"))
    exact([f["path"] for f in graph["files"]], [entry(stem)], "wrong source graph")
    report = dict(command=command, exit=code, files={entry(stem): digest(ROOT / entry(stem))},
                  models=sorted(graph["models"]), lowered=graph["lowered"],
                  inventory=sorted(graph["inventory"], key=lambda row: row["model"]))
    print(encode(report), file=sys.stderr, flush=True)
    check_lowering(report, name, stem)
    return report


def collect(root: Path, stem: str, model: str, env: dict[str, str]) -> dict:
    command = [stem + "/gate/spock", "check", entry(stem), "--model", model]
    stock = invoke(root, command + ORDINARY, env)
    log = root / (model + ".jsonl")
    log.touch(exist_ok=False)
    answer = invoke(root, command + FLAGS, dict(env, SPOCK_SOURCE_COSTS=str(log)))
    raw = log.read_text()
    print(raw, end="", file=sys.stderr, flush=True)
    return dict(command=command, files={entry(stem): digest(ROOT / entry(stem))}, stock=stock,
                answer=answer, attempts=[decode(line) for line in raw.splitlines()])


def mutations(packet: dict, stem: str, revision: str, pins: dict[str, str]) -> None:
    good, bad = models(stem)
    previous = packet["cases"][good]["answer"][1]["result"]["receipt"]["request"]
    if stem == GUARD:
        # Includes the observed inner action, wrong cap, swapped models, stale log and missing audit.
        with redirect_stdout(sys.stderr):
            guard_pair.mutations(guard_case(packet["cases"][bad]), previous)

    def reject(changed: dict, reason: str) -> None:
        try:
            validate_packet(encode(changed), revision, pins)
        except ValueError as error:
            require(str(error).partition(":")[0] == reason, str(error))
            print(stem, "rejected", reason, file=sys.stderr, flush=True)
            return
        raise ValueError(f"accepted mutant: {reason}")

    changed = deepcopy(packet)
    changed["features"][stem + "/gate"].pop()
    reject(changed, "wrong feature set")
    changed = deepcopy(packet)
    changed["cases"][bad]["attempts"][-1]["request"] = previous
    reject(changed, "attempt for another request")
    if stem == PATTERN:
        changed = deepcopy(packet)
        changed["cases"][bad]["answer"][1]["result"]["temporal"]["properties"][0]["position"] = 3
        reject(changed, "temporal claim")
        changed = deepcopy(packet)
        changed["cases"][bad]["answer"][1]["result"]["failure"]["propertyFalse"]["index"] = False
        reject(changed, "temporal claim")
        changed = deepcopy(packet)
        changed["cases"][good]["attempts"][-1]["audit"]["processes"] = 0
        reject(changed, "invalid audit process count")


def pair(root: Path, stem: str, other: str, revision: str, env: dict[str, str]) -> tuple[dict, dict]:
    before = {key + DUMP: digest(root / (key + DUMP)) for key in DEFAULTS}
    reports = {key: lowering(root, key, stem, env) for key in DEFAULTS}
    name = stem + "/gate"
    build(root, name, FEATURES[stem])
    lean = Path(subprocess.check_output(["elan", "which", "lean"], cwd=ROOT / "formal/Surface",
                                        text=True, env=env).strip())

    paths = {tool: lean if tool == "lean" else root / tool for tool in tool_names(stem)}
    before.update({tool: digest(path) for tool, path in paths.items() if tool not in before})
    print(stem, "tools", encode(before), file=sys.stderr, flush=True)
    reports[name] = lowering(root, name, stem, env)
    isolation = lowering(root, name, other, env)
    cases = {model: collect(root, stem, model, env) for model in models(stem)}
    packet = dict(diagnostic="flag-profiles", id=IDS[stem], revision=revision, run=uuid.uuid4().hex,
                  tools=before, features=profiles(stem), ordinary=ORDINARY, flags=FLAGS,
                  lowering=reports, isolation=isolation, cases=cases)
    pins = {tool: digest(path) for tool, path in paths.items()}
    validate_packet(encode(packet), revision, pins)
    mutations(packet, stem, revision, pins)
    return packet, pins


def main(revision: str) -> None:
    require(pinned(revision, 40), "expected full source revision")
    with TemporaryDirectory(dir=os.environ.get("XDG_RUNTIME_DIR")) as tmp:
        root = Path(tmp).resolve()
        home = root / "home"
        home.mkdir()
        env = dict(os.environ, HOME=str(home), ELAN_HOME=os.environ.get("ELAN_HOME", str(Path.home() / ".elan")))
        env.pop("SPOCK_SOURCE_COSTS", None)
        for name, features in DEFAULTS.items():
            build(root, name, features)
        requests, runs = set(), set()
        failed = []
        for stem, other in ((GUARD, PATTERN), (PATTERN, GUARD)):
            try:
                packet, hashes = pair(root, stem, other, revision, env)
                require(packet["run"] not in runs, "reused collection run")
                runs.add(packet["run"])
                for case in packet["cases"].values():
                    request = case["answer"][1]["result"]["receipt"]["request"]
                    require(request not in requests, "reused request across profiles")
                    requests.add(request)
                raw = (encode(packet) + "\n").encode()
                pins = dict(revision=revision, run=packet["run"], tools=hashes, sha256=sha256(raw).hexdigest())
                print("PINS", stem, encode(pins), file=sys.stderr, flush=True)
                sys.stdout.buffer.write(raw)
                sys.stdout.buffer.flush()
            except (ValueError, KeyError, TypeError, IndexError, OSError, subprocess.SubprocessError):
                # Preserve the refusal and still exercise the independent extension once.
                traceback.print_exc()
                failed.append(stem)
        require(not failed, f"failed profiles: {failed}")


if __name__ == "__main__":
    main(*sys.argv[1:])
