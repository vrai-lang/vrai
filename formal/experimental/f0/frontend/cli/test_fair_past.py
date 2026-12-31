"""F0030 fair past and F0031 delivery of checked evidence through the installed command."""
from collections.abc import Callable, Iterator
from copy import deepcopy
from hashlib import sha256
import json
import os
import re
from pathlib import Path
import shutil
import signal
import subprocess
import sys
from tempfile import TemporaryDirectory

import check

ROOT = check.HERE.parents[4]
HISTORY = Path("ci/language_pairs/first/history.spock")
BOUND = Path("formal/experimental/f0/frontend/v11_past/fair_prefix/examples/bound.spock")
FLAG = "--experimental-fair-past"
CERT = "--experimental-source-certificate"

MODEL = """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State {
        if self.n == 0 { any { State { n: 3 }, State { n: 1 } } }
        else if self.n == 1 { State { n: 2 } } else { self }
    }
    action advance(self) -> State { State { n: 2 } }
    fn bad(self) -> Bool { self.n == 3 }
    fn zero(self) -> Bool { self.n == 0 }
    fn nonzero(self) -> Bool { self.n != 0 }
    fn ordered() -> Temporal { always(!once(State::bad)) }
}
model example {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::advance)];
    properties = [State::ordered];
}
"""


def require(ok: bool, why: object) -> None:
    if not ok:
        raise RuntimeError(why)


def invoke(binary: Path, path: Path, model: str, code: int, *flags: str) -> dict:
    call = subprocess.run([binary, "check", path, "--model", model, "--json", *flags],
                          cwd=ROOT, stdout=subprocess.PIPE, timeout=1800)
    require(call.returncode == code, (model, flags, code, call.returncode, call.stdout[:2000]))
    return json.loads(call.stdout)


def pair(binary: Path, path: Path, model: str, code: int, ns: tuple[int, ...] = ()) -> dict:
    engine = invoke(binary, path, model, code, FLAG, "--local", "--no-config", "--workers", "1", "--no-cache")
    output = invoke(binary, path, model, code, FLAG, CERT)
    result = output["result"]
    require(output["model"] == model and output["experimental"] is True and output["unsigned"] is True, output)
    if code == 150:
        require(result["status"] == "unverified" and "receipt" not in result, result)
        require(engine["outcome"]["kind"] not in ("ok", "property"), engine)
        return result
    audit = result["receipt"]
    require(set(output) == {"model", "experimental", "unsigned", "profile", "result"}
            and "experimental-ghost-carriers" in output["profile"], output)
    require(result["engine"] == "finite" and result["semantics"] == "v1.1"
            and result["ordinary"]["seconds"] >= 0 and re.fullmatch("[a-f0-9]{64}", audit["request"]), result)
    require(audit["statement"] == "FairPastStatementV11.Claim" and audit["model"] == model, audit)
    require(audit["status"] == result["status"] == ("verified-full" if code == 0 else "refuted"), result)
    require(audit["duties"]["property"]["index"] == 0 and audit["duties"]["name"] == "State::ordered", audit)
    for key in ("model", "outcome", "trace", "unchecked", "back_to", "back_step", "trace_kind"):
        require(result["ordinary"].get(key) == engine.get(key), (key, result, engine))
    require(not engine["unchecked"] and engine.get("back_to") is None and engine.get("back_step") is None, engine)
    states = [step["state"] for step in engine["trace"]]
    require([s["n"] for s in states] == list(ns), engine)
    if code == 1:
        require(audit["at"] == len(ns) - 1 and audit["prefix"] == states, audit)
        require(audit["lasso"]["states"][:len(ns)] == states, audit)
    else:
        require(not {"prefix", "at", "lasso"}.intersection(audit), audit)
    print("audited", model, audit["status"], ns, audit["request"], flush=True)
    return result


def reject_replay(job: Path, module: str, file: str, data: bytes, lean: Path, lib: Path) -> None:
    """Compile against existing literals. Never run search again or change the actual job."""
    with TemporaryDirectory() as tmp:
        trial = Path(tmp) / "mutant"
        shutil.copytree(job, trial)
        (trial / file).write_bytes(data)
        (trial / "audited.json").unlink()
        (trial / f"{module}.olean").unlink()
        try:
            check.compile_module(lean, lib, trial, module)
        except check.Refusal as error:
            log = (trial / f"{module}.log").read_text()
            require(str(error) == f"{module} failed" and "error" in log
                    and any(why in log.lower() for why in ("mismatch", "prefix drift", "unsupported query",
                                                           "kernel", "has type", "state type")), log[:2000])
            return
        raise RuntimeError(f"accepted stale {file}")


def reject_changed_instances(binary: Path, path: Path, change: str) -> None:
    """Alter only stdout after the real checker writes the independent Lean audit."""
    with TemporaryDirectory() as tmp:
        shim = Path(tmp) / "python3"
        shim.write_text(f"""#!{sys.executable}
import json, subprocess, sys
data = subprocess.check_output([sys.executable, *sys.argv[1:]], input=sys.stdin.buffer.read())
receipt = json.loads(data)
instances = receipt["duties"]["instances"]
if {change!r} == "drop":
    instances.pop()
elif {change!r} == "duplicate":
    instances.append(instances[-1])
else:
    instances[1], instances[2] = instances[2], instances[1]
print(json.dumps(receipt, separators=(",", ":")))
""")
        shim.chmod(0o700)
        call = subprocess.run([binary, "check", path, "--model", "bound", "--json", FLAG, CERT],
                              cwd=ROOT, env=dict(os.environ, PATH=tmp + os.pathsep + os.environ["PATH"]),
                              stdout=subprocess.PIPE, timeout=1800)
        result = json.loads(call.stdout)["result"]
        require(call.returncode == 150 and result["status"] == "unverified" and "receipt" not in result
                and result["reason"].startswith("missing or changed fair past audit:"), result)


# A periodic fair suffix must actually move. The two parameter bindings are
# enabled only at the initial state. Both the step and refinement are checked.
CYCLE = """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action tick(self) -> State { State { n: if self.n == 2 { 3 } else { 2 } } }
    action pick(self, target: Int) -> State { require self.n == 0; State { n: target } }
    fn same(self) -> State { self }
    fn bounded(self) -> Bool { self.n <= 3 }
    fn moves(self, next: State) -> Bool { next.n <= 3 }
    fn seen(self) -> Bool { self.n == 1 }
    fn pulse(self) -> Bool { self.n == 2 }
    fn ordered() -> Temporal { always(State::pulse ==> once(State::seen)) }
}
spec clock {
    init = State::init;
    next = State::tick;
}
model cycle {
    init = State::init;
    next = State::tick;
    invariants = [State::bounded];
    step_properties = [State::moves];
    refines = [clock via State::same];
    fairness = [
        weakly_fair(State::tick),
        all target in {1, 2} { strongly_fair(fn(s: State) { s.pick(target) }) }
    ];
    properties = [State::ordered];
}
"""


# Replace only the checker process for Rust boundary tests. Rebind the digest
# because engine.seconds varies. A crossed receipt deliberately keeps its hash.
CHECKER = """
from hashlib import sha256
import json, os, signal, sys
from pathlib import Path
home = Path(__file__).parent
place = Path(os.environ["TMPDIR"])
raw = sys.stdin.buffer.read()
mode, receipt = json.loads((home / "case").read_text())
(home / "started").write_text(json.dumps([str(place), os.getpid()]))
if mode == "failed":
    sys.exit(1)
if mode in ("SIGINT", "SIGTERM", "memory", "timeout"):
    signal.alarm(30)
    if mode == "memory":
        held = bytearray(320 << 20)
    elif mode != "timeout":
        os.kill(int(os.environ["SPOCK_SOURCE_PARENT"]), getattr(signal, mode))
    signal.pause()
    sys.exit(2)
if mode != "cross":
    receipt["request"] = sha256(raw).hexdigest()
data = json.dumps(receipt, separators=(",", ":")).encode()
if mode == "duplicate":
    data = b'{"status":"verified-full",' + data[1:]
audit = place / "fair-past" / "audited.json"
audit.parent.mkdir()
if mode == "symlink":
    (place / "other").write_bytes(data)
    audit.symlink_to(place / "other")
elif mode != "missing":
    audit.write_bytes(data)
sys.stdout.buffer.write(data)
"""


def boundary(binary: Path, model: str, receipt: dict, mode: str = "reply",
             *, closed: bool = False) -> subprocess.CompletedProcess:
    with TemporaryDirectory() as tmp:
        home = Path(tmp)
        shim = home / "python3"
        shim.write_text(f"#!{sys.executable}\n" + CHECKER)
        shim.chmod(0o700)
        (home / "case").write_text(json.dumps([mode, receipt]))
        args = [binary, "check", HISTORY, "--model", model, "--json", FLAG, CERT]
        if mode == "memory":
            args.extend(["--experimental-source-memory", "256M"])
        if mode == "timeout":
            args.extend(["--experimental-source-seconds", "2"])
        output = subprocess.PIPE
        if closed:
            reader, output = os.pipe()
            os.close(reader)
        try:
            call = subprocess.run(args, cwd=ROOT, stdout=output, stderr=subprocess.PIPE, timeout=45,
                                  env=dict(os.environ, PATH=tmp + os.pathsep + os.environ["PATH"]))
        finally:
            if closed:
                os.close(output)
        started = home / "started"
        require(started.is_file(), (mode, call.returncode, call.stdout, call.stderr))
        place, pid = json.loads(started.read_text())
        require(not Path(place).exists(), ("leaked TMPDIR", place))
        try:
            os.killpg(pid, 0)
        except ProcessLookupError:
            return call
        raise RuntimeError(f"checker group {pid} survived {mode}")


def refused(call: subprocess.CompletedProcess, reason: str) -> None:
    require(call.returncode == 150 and call.stdout.count(b"\n") == 1 and call.stdout.endswith(b"\n"),
            (call.returncode, call.stdout, call.stderr))
    output = json.loads(call.stdout)
    result = output["result"]
    require(output["experimental"] is True and output["unsigned"] is True
            and set(result) == {"status", "reason"} and result["status"] == "unverified"
            and result["reason"].startswith(reason), (reason, output))


def receipt_faults(good: dict, bad: dict) -> Iterator[tuple[str, str, dict, str, str]]:
    request = "fair past request drift"
    prefix = "fair past prefix drift"
    outcome = "fair past outcome drift"
    audit = "missing or changed fair past audit:"
    yield "exchanged receipt", "history_ok", bad, "cross", request
    yield "stale request", "history_bad", dict(bad, request="0" * 64), "cross", request
    yield "no audit", "history_ok", good, "missing", audit
    yield "failed proposal", "history_ok", good, "failed", "source checker failed"
    yield "symlink audit", "history_ok", good, "symlink", audit
    yield "duplicate key", "history_ok", good, "duplicate", "duplicate field `status`"
    yield "unknown key", "history_ok", dict(good, extra=0), "reply", "unknown field `extra`"
    for key in ("prefix", "at", "lasso"):
        yield "null " + key, "history_ok", dict(good, **{key: None}), "reply", "invalid type: null"
    witness = {k: bad[k] for k in ("prefix", "at", "lasso")}
    yield "holds with witness", "history_ok", dict(good, **witness), "reply", outcome
    yield "absent witness", "history_bad", {k: v for k, v in bad.items() if k not in witness}, "reply", outcome
    for key, value in (("status", "verified-full"), ("model", "other"), ("statement", "other")):
        yield key, "history_bad", dict(bad, **{key: value}), "reply", request
    loop = bad["lasso"]
    wrong = list(reversed(bad["prefix"]))
    wrong_loop = dict(loop, states=wrong + loop["states"][len(wrong):])
    yield "ordinary trace", "history_bad", dict(bad, prefix=wrong, lasso=wrong_loop), "reply", prefix
    yield "shifted index", "history_bad", dict(bad, at=0), "reply", prefix
    yield "empty prefix", "history_bad", dict(bad, prefix=[]), "reply", prefix
    for label, changed, reason in (
        ("missing back", {"states": loop["states"]}, "missing field `back`"),
        ("empty loop", dict(loop, states=[]), prefix),
        ("wrong loop start", dict(loop, states=[{"n": 9}, *loop["states"][1:]]), prefix),
        ("last back", dict(loop, back=len(loop["states"]) - 1), prefix),
    ):
        yield label, "history_bad", dict(bad, lasso=changed), "reply", reason
    d = bad["duties"]
    absent = dict(bad, duties={k: v for k, v in d.items() if k != "steps"})
    yield "missing steps", "history_bad", absent, "reply", "missing field `steps`"
    for key, value in (("name", "other"), ("property", dict(d["property"], index=1)),
                       ("instances", []), ("refinements", [d["property"]]),
                       ("invariants", [0]), ("steps", {"position": 0, "names": ["other"]})):
        yield "duties." + key, "history_bad", dict(bad, duties=dict(d, **{key: value})), "reply", request


def installed_controls(binary: Path, good: dict, bad: dict, passed: Callable[[str], None]) -> None:
    for model, receipt, code in (("history_ok", good, 0), ("history_bad", bad, 1)):
        call = boundary(binary, model, receipt)
        require(call.returncode == code, (model, call.stdout, call.stderr))
        actual = json.loads(call.stdout)["result"]["receipt"]
        require(actual == dict(receipt, request=actual["request"]), actual)
        passed("unaltered checker control " + model)
    for label, model, receipt, mode, reason in receipt_faults(good, bad):
        refused(boundary(binary, model, receipt, mode), reason)
        passed("Rust refusal " + label)
    for mode, reason in (("timeout", "2 seconds"), ("memory", "256 MB of memory")):
        refused(boundary(binary, "history_ok", good, mode), "not proven: the run reached its limit of " + reason)
        passed("watchdog " + mode)
    broken = boundary(binary, "history_ok", good, "memory", closed=True)
    require(broken.returncode == 150 and b"panicked" not in broken.stderr, broken)
    passed("watchdog with closed stdout")
    for sig in (signal.SIGTERM, signal.SIGINT):
        call = boundary(binary, "history_ok", good, sig.name)
        require((call.returncode, call.stdout) == (128 + sig, b""), call)
        passed(sig.name + " clean shutdown")
    bare = [binary, HISTORY, "--model", "history_ok", "--json", FLAG]
    ordinary = subprocess.run(bare, cwd=ROOT, capture_output=True, timeout=60)
    require(ordinary.returncode == 0 and "result" not in json.loads(ordinary.stdout)
            and json.loads(ordinary.stdout)["outcome"]["kind"] == "ok", ordinary)
    certified = subprocess.run([*bare, CERT], cwd=ROOT, capture_output=True, timeout=1800)
    require(certified.returncode == 0, certified)
    result = json.loads(certified.stdout)["result"]
    require(result["status"] == "verified-full"
            and result["receipt"] == dict(good, request=result["receipt"]["request"]), result)
    passed("bare ordinary and certified dispatch")
    for flags in (["--experimental-fair-deadline"], ["--experimental-expectation-grade"],
                  ["--experimental-source-hint", str(HISTORY)], ["--experimental-allow-projection"]):
        call = subprocess.run([*bare, CERT, *flags], cwd=ROOT, capture_output=True, timeout=60)
        refused(call, "incompatible option experimental_fair_past" if "deadline" in flags[0]
                else "fair past requires the complete, unhinted model")
        passed("incompatible " + flags[0])


def exercise(binary: Path, dump: Path, folder: Path) -> None:
    total = 0

    def passed(label: str) -> None:
        nonlocal total
        total += 1
        print("PASS", total, label, flush=True)

    temp = folder / "bound.spock"
    shutil.copy(ROOT / BOUND.with_name("limit.spock"), folder)
    # At 2, move_to(1) would stay enabled without a matching next edge.
    trapped = (ROOT / BOUND).read_text().replace("in {2}", "in {1, 2}")
    temp.write_text(trapped)
    pair(binary, temp, "bound", 150)
    passed("unfair move_to(1) at 2")
    guarded = trapped.replace("State { n: target }", "require self.n == 0; State { n: target }")
    temp.write_text(guarded.replace("in {1, 2}", "in 0..0"))
    pair(binary, temp, "bound", 150)
    passed("empty binder domain")
    temp.write_text(guarded)
    invoke(binary, temp, "bound", 150, "--local", "--no-config", "--no-cache")
    passed("multi-value default refusal")
    result = pair(binary, temp, "bound", 1, (0, 2))
    receipt = result["receipt"]
    loop = receipt["lasso"]
    require(all(s == {"n": 2} for s in loop["states"][1:]) and
            (loop["back"] is None or 1 <= loop["back"] < len(loop["states"]) - 1), loop)
    weak, strong = receipt["duties"]["written"]
    require([weak["index"], strong["index"]] == [0, 1] and weak["position"] == strong["position"], receipt)
    expected = [{"clause": weak, "strong": False, "names": [], "values": []},
                *[{"clause": strong, "strong": True, "names": ["target"], "values": [v]} for v in (1, 2)]]
    require(receipt["duties"]["instances"] == expected, receipt)
    passed("mixed strengths, two targets and fair stutter at 2")
    for change in ("drop", "duplicate", "reorder"):
        reject_changed_instances(binary, temp, change)
        passed(change + " bound instance against Lean audit")

    # Keep the actual proof artifacts long enough to check rejection of altered inputs.
    engine = result["ordinary"]
    graph = json.loads(subprocess.check_output([dump, temp], cwd=ROOT))
    require(len(graph["files"]) == 2 and not any(graph["lowered"].values()), graph.keys())
    graph["lowered"] = {}
    request = dict(graph=graph, model="bound", limit=10000, engine=engine,
                   name="State::ordered", strengths=[False, True])
    raw = json.dumps(request).encode()
    check.MARKER = folder / "setup"
    job = folder / "fair-past"
    try:
        audit = json.loads(check.fair_past(raw))
    finally:
        for log in sorted(job.glob("*.log")):
            print(log.name, log.read_text()[:3000], flush=True)
        check.MARKER = None
    require(audit["request"] == sha256(raw).hexdigest(), audit)
    require(audit["duties"] == receipt["duties"], audit)
    passed("imported constant and fixed binder")
    for label in ("wrong clause", "wrong order", "wrong strength", "empty group", "extra group", "arity"):
        changed = deepcopy(audit)
        duties = changed["duties"]
        items = duties["instances"]
        if label == "wrong clause":
            items[-1]["clause"]["position"] += 1
        elif label == "wrong order":
            duties["written"].reverse()
        elif label == "wrong strength":
            items[-1]["strong"] = False
        elif label == "empty group":
            del items[1:]
        elif label == "extra group":
            items.append(items[0])
        else:
            items[-1]["values"].clear()
        try:
            check.fair_past_receipt(changed, request, audit["request"])
        except check.Refusal:
            passed(label)
        else:
            raise RuntimeError(label)
    lean = check.compiler()
    lib = check.library(lean)
    for label, key, value in (("wrong model", "model", b"elsewhere"),
                              ("missing import", "graph.json", json.dumps(dict(graph, files=graph["files"][:1])).encode())):
        reject_replay(job, "FairPastConfirm", key, value, lean, lib)
        passed(label)
    # Each of these graphs loads in its own right. None matches the compiled claim.
    for label, before, after in (("strength", "strongly_fair", "weakly_fair"),
                                 ("binder", "in {1, 2}", "in {2}"),
                                 ("value", "in {1, 2}", "in {1, 3}"),
                                 ("occurrence", "    properties = [State::ordered];", "")):
        source = guarded.replace(before, after)
        if label == "occurrence":
            source = source.replace("    fairness =", before + "\n    fairness =")
        temp.write_text(source)
        # Keep entry and span identities fixed where unchanged.
        altered = json.loads(subprocess.check_output([dump, temp], cwd=ROOT))
        require(not any(altered["lowered"].values()), altered.keys())
        revised = deepcopy(graph)
        revised["files"][0]["ast"] = altered["files"][0]["ast"]
        reject_replay(job, "FairPastConfirm", "graph.json", json.dumps(revised).encode(), lean, lib)
        passed("stale " + label)
    for label in ("state", "stutter"):
        report = deepcopy(engine)
        if label == "state":
            report["trace"][1]["state"]["n"] = 1
        else:
            report["trace"].insert(0, report["trace"][0])
        reject_replay(job, "FairPastConfirm", "engine.json", json.dumps(report).encode(), lean, lib)
        passed("stale " + label)
    for label in ("failure index", "loop edge", "unfair loop"):
        proof = json.loads((job / "fair.json").read_bytes())
        if label == "failure index":
            proof["at"] = 0
        elif label == "loop edge":
            proof["loop"]["back"] = 0
        else:
            proof["loop"] = {"states": proof["trace"][:1], "back": None}
        reject_replay(job, "FairPastDecision", "fair.json", json.dumps(proof).encode(), lean, lib)
        passed("stale " + label)
    for key, value in (("back_to", 0), ("back_step", {}), ("trace_kind", "branching_prefix"),
                       ("unchecked", ["State::ordered"])):
        try:
            check.fair_past_inputs(json.dumps(dict(request, engine=dict(engine, **{key: value}))).encode())
        except check.Refusal:
            passed("reject " + key)
        else:
            raise RuntimeError(key)
    for key, value in (("at", 0), ("request", "0" * 64), ("model", "other"), ("prefix", [])):
        try:
            check.fair_past_receipt(dict(audit, **{key: value}), request, sha256(raw).hexdigest())
        except check.Refusal:
            passed("stale receipt " + key)
        else:
            raise RuntimeError(key)

    for model in ("history_ok", "history_bad"):
        invoke(binary, HISTORY, model, 150, "--local", "--no-config", "--no-cache")
        passed(model + " default refusal")
    good = pair(binary, HISTORY, "history_ok", 0)["receipt"]
    passed("history_ok")
    bad = pair(binary, HISTORY, "history_bad", 1, (0, 2))["receipt"]
    loop = bad["lasso"]
    require(all(s == {"n": 2} for s in loop["states"][1:]) and
            (loop["back"] is None or 1 <= loop["back"] < len(loop["states"]) - 1), loop)
    passed("history_bad")
    installed_controls(binary, good, bad, passed)
    cycle = folder / "cycle.spock"
    cycle.write_text(CYCLE)
    rich = pair(binary, cycle, "cycle", 1, (0, 2))["receipt"]
    duties = rich["duties"]
    require(rich["lasso"]["back"] is not None and duties["steps"]["names"]
            and duties["invariants"] and duties["refinements"]
            and [i["strong"] for i in duties["instances"]] == [False, True, True]
            and [i["values"] for i in duties["instances"]] == [[], [1], [2]], rich)
    passed("periodic suffix with step, invariant, refinement and mixed duties")
    cycle.write_text(CYCLE.replace("self.n == 1", "self.n == 0"))
    pair(binary, cycle, "cycle", 0)
    passed("periodic suffix after seeing the initial state")
    single = pair(binary, BOUND, "bound", 1, (0, 2))
    require(single["receipt"]["duties"]["instances"] == [expected[0], expected[2]], single)
    passed("installed singleton import")
    temp.write_text(guarded.replace("self.n == 1", "self.n == 0"))
    positive = pair(binary, temp, "bound", 0)
    require(positive["receipt"]["duties"]["instances"] == expected, positive)
    passed("both targets disabled after advance, property holds")
    for flags in (("--experimental-source-limit", "1"), ("--experimental-allow-projection",)):
        refusal = invoke(binary, HISTORY, "history_ok", 150, FLAG, CERT, *flags)
        require(refusal["result"]["status"] == "unverified", refusal)
        passed(flags[0])

    path = folder / "example.spock"

    def sample(label: str, source: str, code: int, ns: tuple[int, ...] = ()) -> None:
        path.write_text(source)
        pair(binary, path, "example", code, ns)
        passed(label)

    sample("trap only", MODEL, 150)
    sample("fair failure after trap", MODEL.replace("self.n == 3", "self.n == 3 || self.n == 2"), 1, (0, 1, 2))
    sample("no starts", MODEL.replace("State { n: 0 }", "require false; State { n: 0 }"), 150)
    advance = "advance(self) -> State { State { n: 2 }"
    sample("all trapped", MODEL.replace(advance, advance.replace("n: 2", "n: 9")), 150)
    sample("suffix fault", MODEL.replace("self.n == 3", "self.n == 0").replace(
        advance, advance.replace("n: 2", "n: 2 / (1 - self.n)")), 150)
    diamond = (MODEL.replace("n: 3 }, State { n: 1", "n: 2 }, State { n: 1")
               .replace("self.n == 1 { State { n: 2", "self.n < 3 { State { n: 3")
               .replace("State::advance", "State::next").replace("self.n != 0", "self.n == 1")
               .replace("!once(State::bad)", "State::bad ==> once(State::nonzero)"))
    sample("join", diamond, 1, (0, 2, 3))
    sample("reordered join", diamond.replace("n: 2 }, State { n: 1", "n: 1 }, State { n: 2"), 1, (0, 2, 3))
    parked = MODEL.replace("next = State::next", "next = State::park").replace(
        advance + " }", "park(self) -> State { self }").replace(
        "State::advance", "State::park")
    for query, code, ns in (("previously(State::zero)", 1, (0,)),
                            ("!previously(State::zero)", 1, (0, 0)),
                            ("weak_previously(State::nonzero)", 1, (0, 0)),
                            ("!prev_distinct(State::zero)", 0, ())):
        sample(query, parked.replace("!once(State::bad)", query), code, ns)
    print(f"FAIRPAST installed optimize={sys.flags.optimize} controls={total}", flush=True)


if __name__ == "__main__":
    with TemporaryDirectory() as directory:
        exercise(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(directory))
