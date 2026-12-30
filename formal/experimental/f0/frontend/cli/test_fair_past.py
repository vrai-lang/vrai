"""F0030 joint opt-in and fresh kernel replay against deliberately stale evidence."""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import shutil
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


def exercise(binary: Path, dump: Path, folder: Path) -> None:
    total = 0

    def passed(label: str) -> None:
        nonlocal total
        total += 1
        print("PASS", total, label, flush=True)

    # Keep the actual proof artifacts long enough to check rejection of altered inputs.
    engine = invoke(binary, BOUND, "bound", 1, FLAG)
    graph = json.loads(subprocess.check_output([dump, BOUND], cwd=ROOT))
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
    require(audit["duties"]["instances"][1]["values"] == [2], audit)
    passed("imported constant and fixed binder")
    lean = check.compiler()
    lib = check.library(lean)
    for label, key, value in (("wrong model", "model", b"elsewhere"),
                              ("missing import", "graph.json", json.dumps(dict(graph, files=graph["files"][:1])).encode())):
        reject_replay(job, "FairPastConfirm", key, value, lean, lib)
        passed(label)
    # Each of these graphs loads in its own right. None matches the compiled claim.
    temp = folder / "bound.spock"
    shutil.copy(ROOT / BOUND.with_name("limit.spock"), folder)
    for label, before, after in (("strength", "strongly_fair", "weakly_fair"),
                                 ("binder", "in {2}", "in {1}"),
                                 ("occurrence", "    properties = [State::ordered];", "")):
        source = (ROOT / BOUND).read_text().replace(before, after)
        if label == "occurrence":
            source = source.replace("    fairness =", before + "\n    fairness =")
        temp.write_text(source)
        # Keep entry and span identities fixed where unchanged.
        altered = json.loads(subprocess.check_output([dump, temp.name], cwd=folder))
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
    pair(binary, HISTORY, "history_ok", 0)
    passed("history_ok")
    pair(binary, HISTORY, "history_bad", 1, (0, 2))
    passed("history_bad")
    pair(binary, BOUND, "bound", 1, (0, 2))
    passed("installed import")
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
