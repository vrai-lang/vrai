"""Exercise an opt-in binary and attack the boundary between the Lean phases."""
from collections.abc import Callable
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import ctypes
import inspect
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile
from time import perf_counter, sleep

import check
from smoke import PROFILE

sys.path.insert(0, str(check.HERE.parent / "canonical"))
import names  # noqa: E402 - share the canonical reader's controls.
sys.path.append(str(check.HERE.parent))
from worker_limit import limited  # noqa: E402
from suite_files import files, require_unique  # noqa: E402

EXERCISES = check.HERE / "exercises"
Group = Callable[["Exercise"], None]

ROOT = check.HERE.parents[4]
LOST = "spock/specs/lost_update.spock"
FAIR = "spock/specs/fair_recovery.spock"
SIMPLE = "spock/specs/simple.spock"
CLOCK = "spock/specs/real_time_hour_clock.spock"
STOCK = "spock/examples/stock_ledger.spock"
PHASES = "spock/specs/two_phase.spock"
BARRIER = "spock/specs/barrier.spock"
QUORUM = "spock/examples/quorum_rational.spock"
FRAMES = "spock/examples/protocol_frames.spock"
ORDERS = "spock/examples/order_pipeline.spock"
ESCROW = "spock/examples/escrow_ghost.spock"
HARDEST = "spock/specs/die_hardest.spock"
PARTIES = "spock/specs/acp_sb.spock"
BARRIERS = "spock/specs/barriers.spock"
MUSEUM = "spock/examples/museum_capacity.spock"
PRISONER = "spock/specs/prisoner.spock"
PRISONERS = "spock/specs/prisoners.spock"
RINGS = "spock/specs/ewd998.spock"
BAKERY = "spock/specs/bakery.spock"
SEATS = "spock/examples/seat_reservations.spock"
IDIOMS = "spock/specs/history_idioms.spock"
LEASE = "spock/examples/lease_deadline.spock"
RELEASE = "spock/examples/signed_release.spock"
SHIPPING = "spock/specs/shipping_history.spock"
MIXED = "formal/experimental/f0/frontend/v11_past/controls/mixed.spock"
PREVIOUS = "formal/experimental/f0/frontend/v11_past/controls/previous.spock"
CONFINED = "formal/experimental/f0/frontend/v11_confined/controls/confined.spock"
STEPS = "formal/experimental/f0/frontend/v11/controls/step_props.spock"
REFINING = "formal/experimental/f0/frontend/cli/refining.spock"
ROUTES = "spock/examples/recovery_routes.spock"
CHOICES = "spock/specs/recovery_choices.spock"
TOWNS = "formal/experimental/f0/frontend/v11_branch/controls/plain.spock"
INNER = "formal/experimental/f0/frontend/v11_branch/controls/nested.spock"
BOUNDS = "formal/experimental/f0/frontend/v11_branch/controls/bounded.spock"
BESIDE = "formal/experimental/f0/frontend/v11_branch/controls/mixed.spock"
COIN = "spock/examples/retry_delivery.spock"
RETRYING = "spock/specs/retrying_delivery.spock"
DRAWS = "formal/experimental/f0/frontend/v11_prob/controls/chances.spock"
UNREAD = "formal/experimental/f0/frontend/v11_prob/controls/refused.spock"
# Written for the engine's packed states, before there was a proof about chances.
PACKED = "spock/crates/spock/tests/fixtures/packed_probability.spock"
MAPS = "formal/experimental/f0/frontend/v11/controls/refine/low.spock"
PETERSON = "spock/specs/peterson.spock"
LOCKED = "spock/specs/increment_locked.spock"
RACY = "spock/specs/increment_racy.spock"
BEANS = "spock/specs/coffee_can.spock"
FIFO = "spock/specs/fifo.spock"
VOUCHER = "spock/specs/voucher_transaction.spock"
HINTS = check.HERE.parent / "v11_sym"
# What the engine says of a model with more states than a replay may hold.
PAST = {"large": True}
# The engine's word of a job for a proof by induction whose claim the source alone decides, as a fixture needs it.
# What a model past the cap is told if there is no attempt by induction, here because the engine did not say that.
SKIPPED = "limit: state count, without an attempt by induction: "
UNTRIED = SKIPPED + "the engine did not find the model too large"
# What a projected claim is told without consent. A request that went both ways says so for each.
CONSENT_REQUIRED = "projection consent required"
CAPPED = "formal/experimental/f0/frontend/v11_cert/controls/cap.spock"
COUNTERS = "spock/examples/effects/init_order.spock"
LOGS = "spock/examples/effects/keyed_log.spock"
RING = "spock/examples/effects/token_ring.spock"
MATHS = "spock/specs/simple_math.spock"
SUMS = "spock/specs/sums_even.spock"
BATCH = "spock/examples/generic_pipeline.spock"
CLOSURES = "formal/experimental/f0/frontend/v11/controls/generic/closures.spock"
DRIFT = "spock/examples/fp_drift_vs_rational.spock"
FLOATS = "formal/experimental/f0/frontend/v11/controls/floats.spock"
MEANING = "formal/experimental/f0/frontend/v11/controls/float/meaning.spock"
ASSUMED = "formal/experimental/f0/frontend/v11/controls/assume/assume.spock"
FERRY = "spock/examples/tide_ferry.spock"
CONSENSUS = "spock/specs/consensus.spock"
FAIRNESS = "formal/experimental/f0/frontend/v11/controls/temporal/cases.spock"
FAIRLY = "formal/experimental/f0/frontend/v11/controls/fair_refine/cases.spock"
PROCS = "formal/experimental/f0/frontend/v11/controls/fair_refine/procs.spock"
PAR = "spock/specs/par_reach.spock"
MAIL = "formal/experimental/f0/frontend/v11/controls/compose/mail.spock"
PLAIN = "formal/experimental/f0/frontend/v11/controls/compose/plain.spock"
UNBOUNDED = "formal/experimental/f0/frontend/v11/controls/assume/unbounded.spock"
CONSENT = "--experimental-allow-projection"
HINT = "--experimental-source-hint"
SECONDS, MEMORY = "--experimental-source-seconds", "--experimental-source-memory"
# Several groups run at once, so the controls that are not about the limits of a run get more than its default.
ROOM = (SECONDS, "3500", MEMORY, "64G")
CLAIMS = ("verified-full", "verified-full-constrained", "verified-projected", "refuted")
CLOCK_SCOPE = dict(omitted=[["properties", 6]], constraints=[], pending=[])
# What a model with properties leaves open if its claim decides none of them.
OPEN = [["fairness", 2], ["properties", 3]]
FRAMES_SCOPE = dict(omitted=[], constraints=[["constraints", 2]], pending=[])
SLOT = {"predicateFalse": {"slot": 0}}
STEP_SLOT = {"stepPropertyFalse": {"slot": 0}}
SEATS_KEPT = dict(position=5, names=["bookings_kept"])


def failing(kind: str, position: int, index: int = 0) -> dict:
    """A request of `refines` that fails at a start or on a step, by its occurrence."""
    return {f"refinement{kind}": dict(position=position, index=index)}


def judged(*states: object, position: int = 3) -> list[dict]:
    """The properties of a receipt. Each is decided (True), selected and still open (False), or open for a reason."""
    return [dict(position=position, index=i, standing="selected" if isinstance(s, bool) else s, open=s is not True)
            for i, s in enumerate(states)]


def recalled(found: dict) -> list[object]:
    """The same of a claim about the past or a deadline, about branching time or about chances: what each asks, with `open` after it if it
    is. "older" is a property of the older kind."""
    entries = next(found[name] for name in ("branching", "chances", "past") if name in found)["properties"]
    assert [e["index"] for e in entries] == list(range(len(entries))), found
    for e in entries:
        # The newer reader judges only what the older one has no meaning for.
        assert e["asks"] is None or "unsupported" in e["standing"], found
    asks = ["older" if e["asks"] is None else e["asks"]["within"] if isinstance(e["asks"], dict) else e["asks"]
            for e in entries]
    return [(a, "open") if e["open"] else a for a, e in zip(asks, entries)]


def within(found: dict) -> list[tuple[str, bool]]:
    """The same of a claim about a model with constraints: what the parts of each property are about, or why there are
    none, and whether it is decided."""
    entries = found["confined"]["properties"]
    assert [e["index"] for e in entries] == list(range(len(entries))), found
    return [(" ".join(e["standing"].get("selected", e["standing"])), not e["open"]) for e in entries]


def said_of(found: dict) -> list[str]:
    """What a receipt says of each request of `refines`, in order."""
    entries = found.get("refinements", [])
    assert [e["index"] for e in entries] == list(range(len(entries))), found
    return [("unsupported" if isinstance(e["standing"], dict) else e["standing"]) + " open" * e["open"] for e in entries]


def bare(found: dict) -> dict:
    """A conclusion of `check.py` without its receipt, which it must have."""
    # A proof by induction also says whose invariants it stands on.
    assert set(found["receipt"]) - {"invariants"} == {"request", "statement"}, found
    return {k: v for k, v in found.items() if k != "receipt"}


def broken(position: int, index: int = 0) -> dict:
    """The failure of a property, by its occurrence."""
    return {"propertyFalse": dict(position=position, index=index)}


# The shared gate for each kind of claim. Its counts must equal the CLI's.
GATES = {"v1.1": ("V11Audit", '#eval auditRoot ``Job.verified [``F0.V11.readC] "gate"'),
         "symbolic": ("SymAudit", '#eval auditSym ``Job.verified [] "gate"')}
# Mutations of simple::five. Weak drops the conjunct that carries the
# induction. The other two change the transition.
WEAK = ("all i: Proc { self.pc[i] in {B, Done} ==> self.x[i] == 1 }", "true")
BAD_WRITE = ("self.x.update(p, 1)", "self.x.update(p, 0)")
BAD_ROUTE = ("(p + N - 1) % N", "(p + 1) % N")
# Mutations of coffee_can::thousand_beans. One asks more of a step, the other takes no bean out.
BAD_BEANS = {"greedy": ("next.bean_count() < self.bean_count()", "next.bean_count() + 1 < self.bean_count()"),
             "lazy": ("white: self.white - 2", "white: self.white - 1")}
BAD_HOUR = ("else { 1 }", "else { 0 }")
# Instances of two sources with more states than a replay may hold: 70,001 for the ledger.
EIGHT = ("const N = 5;", "const N = 8;")
SEVENTY = ("const STOCK = 2;", "const STOCK = 70000;")
REGULAR = "spock/specs/simple_regular.spock"
# How a Lean snippet hands the certificate `c` of its job to the last step of a proposal.
CERTIFY = """  let g ← Report.input
  let (plan, filters) ← Report.plan
  let .ok context := F0.V11.readC g c.model | throwError "context"
  Select.certify { graph := g, model := c.model, plan, filters, context, steps := none } c """
GUARDED = """
struct State { n: 0..=2 }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State {
        match self.n {
            k if k < 2 => State { n: k + 1 },
            _ => State { n: 0 },
        }
    }
    fn small(self) -> Bool { self.n <= 2 }
}
model counter { init = State::init; next = State::next; invariants = [State::small]; }
"""
COVERS = """
effect Reads { action new() -> Self; spec fn pending(&self) -> Bool; }
struct Book { #count: Int }
impl Reads for Book {
    action new() -> Book { Book { #count: 0 } }
    spec fn pending(&self) -> Bool { self.#count > 0 }
}
struct State { n: 0..=1, #reads: any Reads }
impl State {
    action init() -> State {
        let h = Reads::new();
        State { n: 0, #reads: h }
    }
    action step(self) -> State { State { ..self, n: 1 } }
}
model m { type Reads = Book; init = State::init; next = State::step; covers = [Reads::pending]; }
"""
EXPECTS = """
struct State { n: 0..=2 }
impl State {
    action init() -> State { State { n: 0 } }
    action count(self) -> State { require self.n < 2; State { n: self.n + 1 } }
    action wrap(self) -> State { State { n: (self.n + 1) %% 3 } }
    fn within(self) -> Bool { self.n <= 2 }
    fn low(self) -> Bool { self.n <= 1 }
}
model m { init = State::init; next = State::%s; invariants = [State::%s]; %s }
"""
# More states than a proof in one piece takes. Each step up may fail, and with `waits` the scheduler need not try.
LADDER = """
struct State { n: 0..=40 }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State {
        any {
            { require self.n < 40; random up in {false, true} { if up { State { n: self.n + 1 } } else { self } } },
            { require self.n == 40 || WAITS; self },
        }
    }
    fn top(self) -> Bool { self.n == 40 }
    fn arrives() -> Temporal { almost_surely(eventually(State::top)) }
    fn may_arrive() -> Temporal { positively_exists(eventually(State::top)) }
}
const WAITS: Bool;
model climbs { const WAITS = false; init = State::init; next = State::next; properties = [State::arrives, State::may_arrive]; }
model stays { const WAITS = true; init = State::init; next = State::next; properties = [State::may_arrive, State::arrives]; }
"""
COUNTER = """
struct State {{ credit: Int }}
impl State {{
    action init() -> State {{ State {{ credit: 7 }} }}
    action next(self) -> State {{ Self {{ ..self, credit: {step} }} }}
    fn bounded(self) -> Bool {{ {bound} }}
    fn low(self) -> Bool {{ self.credit <= 8 }}
    fn never(self) -> Bool {{ self.credit < 0 }}
}}
model counter {{
    init = State::init;
    next = State::next;
    invariants = [State::bounded];
    deadlock = false;
}}
"""


class Exercise:
    def __init__(self, binary: Path, dump: Path, home: Path) -> None:
        self.binary, self.dump, self.home = binary, dump, home
        self.stated: dict[tuple[str, str], str] = {}
        self.lean = check.compiler()
        self.lib = check.library(self.lean)
        assert self.lib.resolve().is_relative_to(home.resolve())

    def run(self, source: str, model: str, status: str, *args: str, cwd: Path = ROOT, room: tuple[str, ...] = ROOM,
            keep_receipt: bool = False, **env: str) -> dict:
        start = perf_counter()
        proc = subprocess.run([self.binary, "check", source, "--model", model,
                               "--experimental-source-certificate", *room, *args],
                              cwd=cwd, env=dict(os.environ, **env), stdout=subprocess.PIPE, timeout=3600)
        record = json.loads(proc.stdout)
        result = record.pop("result")
        # Every conclusion, and nothing else, names the request and the one statement that is proved. `dispatch` has
        # which one belongs to which source, and the other groups compare the rest.
        receipt = result.pop("receipt", None)
        assert (receipt is None) == (status == "unverified"), (result, receipt)
        if receipt:
            assert receipt["statement"] in check.MANIFESTS and len(receipt["request"]) == 64, receipt
            self.stated[source, model] = receipt["statement"]
        print(f"{source} {model} {perf_counter() - start:.3f}s", result, flush=True)
        assert record == dict(model=model, experimental=True, unsigned=True, profile=PROFILE)
        assert result["status"] == status
        assert proc.returncode == {"refuted": 1, "refuted-at-excluded-successor": 1, "assumptions-refuted": 1, "unverified": 15}.get(status, 0)
        if status == "unverified":
            assert set(result) == {"status", "reason", "scope"}
        if keep_receipt and receipt:
            result["receipt"] = receipt
        return result

    def mutate(self, name: str, source: str, *edits: tuple[str, str]) -> str:
        text = (ROOT / source).read_text()
        for old, new in edits:
            assert text.count(old) == 1, old
            text = text.replace(old, new)
        (self.home / name).write_text(text)
        return name

    def graph(self, source: str, cwd: Path = ROOT) -> dict:
        graph = json.loads(subprocess.check_output([self.dump, source], cwd=cwd))
        graph["lowered"] = {}
        return graph

    def report(self, source: str, model: str) -> dict:
        """One ordinary suite case, trace included, with its expectation-graded exit."""
        proc = subprocess.run([self.binary, "check", source, "--model", model, "--json", "--no-cache"],
                              cwd=ROOT, stdout=subprocess.PIPE, timeout=60)
        row = json.loads(proc.stdout)
        if not isinstance(row, dict) or not isinstance(row.get("outcome"), dict) or "expected" not in row:
            raise AssertionError((source, model, "missing suite assessment"))
        outcome, expected = row["outcome"], row["expected"]
        kind = outcome.get("kind")
        problem = (source, model, outcome, expected, proc.returncode)

        # A loaded model without an expect clause still reports "ok". Only a
        # file or load error has a null expectation (and possibly no model).
        load_error = kind == "error" and expected is None
        if (type(row.get("version")) is not int or row["version"] != 1
                or row.get("spec") != str(source).removeprefix("./") or "model" not in row
                or (row["model"] != model and not (load_error and row["model"] is None))):
            raise AssertionError(problem)
        pattern = r"ok|deadlock|empty_init|(?:assumption|invariant|step_property|property)(?:\([^()]+\))?"
        if not load_error and not (isinstance(expected, str) and re.fullmatch(pattern, expected)):
            raise AssertionError(problem)

        # suite/assess.rs grades errors before unchecked requirements. Only
        # an expected empty start with nothing unchecked can pass as an error.
        unchecked = row.get("unchecked")
        if kind == "skipped":
            if outcome != dict(kind="skipped", reason="check = false") or "unchecked" in row or "trace" in row:
                raise AssertionError(problem)
            code = 15
        elif (not isinstance(row.get("trace"), list) or not isinstance(unchecked, list)
              or not all(isinstance(u, str) and u for u in unchecked)):
            raise AssertionError(problem)
        elif kind == "error":
            if not isinstance(outcome.get("message"), str) or not outcome["message"] or "location" not in outcome:
                raise AssertionError(problem)
            cause = outcome.get("cause")
            if load_error:
                if "cause" in outcome or unchecked or row["trace"]:
                    raise AssertionError(problem)
            elif cause not in ("empty_init", "undefined", "limit", "budget", "fairness", "internal"):
                raise AssertionError(problem)
            code = 0 if cause == expected == "empty_init" and not unchecked else 150
        else:
            if kind in ("assumption", "invariant", "step_property", "property"):
                name = outcome.get("name")
                if set(outcome) != {"kind", "name"} or not isinstance(name, str) or not name:
                    raise AssertionError(problem)
                matches = expected in (kind, f"{kind}({name})")
            elif kind in ("ok", "deadlock") and set(outcome) == {"kind"}:
                matches = expected == kind
            else:
                raise AssertionError(problem)
            code = 15 if unchecked else 0 if matches else 1

        matched = code == 0
        if (row.get("expectation_matched") is not matched or row.get("passed") is not matched
                or type(proc.returncode) is not int or proc.returncode != code):
            raise AssertionError((problem, "expected exit", code, row.get("expectation_matched"), row.get("passed")))
        return row

    def added(self, source: str) -> str:
        """The source with the model that `v11_sym` adds to it."""
        name = Path(source).name
        text = "\n".join([(ROOT / source).read_text(), (HINTS / "models" / name).read_text()])
        self.place(name, text)
        return name

    def place(self, name: str, text: str) -> None:
        """Groups share the home and some of these files, so none may see half of one."""
        with tempfile.NamedTemporaryFile("w", dir=self.home, delete=False) as part:
            part.write(text)
        os.replace(part.name, self.home / name)

    def fixture(self, entry: str, model: str, source: str = "", cwd: Path = ROOT) -> check.Fixture:
        """The hint of `v11_sym/targets.tsv` for a model, with its settings. It is for the controls of the proof engine,
        which hand it to the writers themselves. The claim's extent is the CLI's own choice, as it is without one."""
        lines = [line.split("\t") for line in (HINTS / "targets.tsv").read_text().splitlines()]
        [row] = [r for r in (dict(zip(lines[0], line, strict=True)) for line in lines[1:])
                 if (r["entry"], r["model"]) == (entry, model)]
        file, name = row["hint"].split("::")
        prover = runpy.run_path(str(HINTS / "prove.py"))
        more = prover["instance"](file, model) if name == prover["TEMPLATE"] else ""
        path = cwd / (source or entry)
        text = path.read_text()
        for used in re.findall(r"^use (\w+)", text, re.M):
            beside = path.with_name(f"{used}.spock")
            if beside.exists() and beside.parent != self.home:
                self.place(beside.name, beside.read_text())
        place = f"fixture_{model}_{path.name}"
        self.place(place, "\n".join([text, (HINTS / file).read_text(), more]))
        options = [] if row["options"] == "-" else row["options"].split()
        # The source's own graph, so that its imports keep their places, with the text that has the hint.
        graph, hinted = self.graph(source or entry, cwd), self.graph(place, self.home)
        graph["files"][0]["ast"], graph["models"] = hinted["files"][0]["ast"], hinted["models"]
        return check.Fixture(graph, name,
                             tuple(x for x in options if not x.startswith(("edges=", "maps=", "rank="))))

    def finite(self, request: dict) -> dict:
        """The route without the proposer, as it runs when the proposer proves nothing."""
        return check.searched(self.lean, self.lib, request)

    def withhold_temporal(self, request: dict, states: int, answers: int = 1) -> None:
        """Keep the real closure but replace the counterexample with a claim that every property holds."""
        engine = request["engine"]
        assert len(engine["certificate"]["nodes"]) == states, engine.keys()
        forged = dict(engine, temporal=dict(answers=["holds"] * answers))
        result = self.finite(dict(request, engine=forged))
        assert result["status"] == "verified-projected", result
        assert set(dict(result["scope"]["omitted"])) == {"properties", "fairness"}, result

    def job(self, name: str, source: str, model: str, cwd: Path = ROOT, propose: bool = True,
            engine: dict | None = None, fixture: check.Fixture | None = None) -> tuple[Path, dict]:
        """Stage one job by hand, with its real proposal or with none. `PAST` as the engine's word asks for a proof by
        induction."""
        graph = self.graph(source, cwd)
        job = self.home / "jobs" / name
        job.mkdir(parents=True)
        inputs = check.stage(job, dict(graph=graph, model=model, consent=True, limit=4200, engine=engine))
        if propose:
            check.propose(self.lean, self.lib, job, inputs, fixture=fixture)
        return job, inputs

    @staticmethod
    def rejected(name: str, reason: str, step, *args) -> str:
        """Require the refusal itself, not merely a failing process."""
        try:
            step(*args)
        except check.Refusal as error:
            assert str(error) == reason, (name, error)
            print(name, "rejected:", error, flush=True)
            return reason
        raise AssertionError(name)

    def lend(self, donor: Path, job: Path) -> None:
        """Give a job the proof of another one, with every module that `Verify` imports. How many depends on the time
        that the proposal took."""
        for olean in donor.glob("*.olean"):
            if olean.stem not in ("Propose", "Audit", "Gate", "Forged"):
                shutil.copyfile(olean, job / olean.name)

    def omissions(self) -> None:
        """A test expectation is dropped unjudged, and the claim says which, where and why. It changes no verdict, it is
        never full, and nothing but the three bare words is dropped."""
        run, home = self.run, self.home

        def place(name: str, step: str, invariant: str, settings: str) -> str:
            self.place(name, EXPECTS % (step, invariant, settings))
            return name

        for name, step, invariant, word, status, states in [
                ("kept", "wrap", "within", "ok", "verified-projected", None),
                ("halts", "count", "within", "deadlock", "refuted", 3),
                ("broken", "wrap", "low", "ok", "refuted", 3),
                ("starts", "wrap", "within", "empty_init", "verified-projected", None)]:
            source = place(f"expect-{name}.spock", step, invariant, f"expect = {word};")
            assert CONSENT_REQUIRED in run(source, "m", "unverified", cwd=home)["reason"]
            found = run(source, "m", status, CONSENT, cwd=home)
            assert found["scope"] == dict(omitted=[["expect", 3]], constraints=[], pending=[]), found
            assert found["omissions"] == [dict(setting=["expect", 3], reason={"test-expectation": word})], found
            # The same source without the expectation: nothing is omitted, and the failure and its length are the same.
            plain = place(f"plain-{name}.spock", step, invariant, "")
            alone = run(plain, "m", "verified-full" if states is None else "refuted", cwd=home)
            assert "omissions" not in alone, alone
            assert (alone.get("failure"), alone.get("states")) == (found.get("failure"), states), (alone, found)
            assert found.get("states") == states, found

        # The place is that of the source also where the statement reads a composed model: one with handlers, and one
        # of a source that imports, where a model takes the setting from the one that it extends.
        (home / "omitted").mkdir(exist_ok=True)

        def expecting(source: str, after: str) -> str:
            text = (ROOT / source).read_text()
            assert text.count(after) == 1, (source, after)
            name = f"omitted/{Path(source).name}"
            self.place(name, text.replace(after, after + "    expect = ok;\n"))
            return name

        mail = expecting(MAIL, "model hg {\n")
        ring = expecting(RING, "model bag {\n")
        self.place("omitted/ring_spec.spock", (ROOT / RING).with_name("ring_spec.spock").read_text())
        for source, model in [(mail, "hg"), (ring, "bag"), (ring, "fifo")]:
            found = run(source, model, "verified-projected", CONSENT, cwd=home)
            print("omitted at", model, found["scope"], found["omissions"], flush=True)
            [one] = found["omissions"]
            assert one["setting"] == ["expect", 0] and found["scope"]["omitted"] == [one["setting"]], found

        # Every other value, a second setting and every other unread setting are refused, by Lean as well as by the
        # engine that is asked first.
        for name, settings in [("call", "expect = ok(State::within);"), ("other-word", "expect = nonsense;"),
                               ("pair", "expect = State::ok;"), ("list", "expect = [ok];"),
                               ("absent-step", "expect = step_property;"),
                               ("no-deadlock", "deadlock = false; expect = deadlock;"),
                               ("twice", "expect = ok; expect = ok;"),
                               ("view", "expect = ok; view = State::within;"),
                               ("unknown", "expect = ok; nothing = 1;")]:
            source = place(f"refused-{name}.spock", "wrap", "within", settings)
            run(source, "m", "unverified", CONSENT, cwd=home)
            behind = self.finite(dict(graph=self.graph(source, home), model="m", consent=True, limit=4200))
            assert behind["status"] == "unverified", (name, behind)
            print("expectation,", name, "refused:", behind["reason"], flush=True)
        # The kernel checks what the claim says of the omission, and the audit binds the packet to it.
        job, inputs = self.job("omission", "expect-kept.spock", "m", cwd=home)
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["omissions"]
        packet = json.loads((job / "packet.json").read_text())
        one = packet["omissions"][0]
        for name, changed in [("dropped omission", None), ("moved omission", [dict(one, setting=["expect", 2])]),
                              ("other reason", [dict(one, reason={"test-expectation": "deadlock"})])]:
            (job / "packet.json").write_text(json.dumps(dict(packet, omissions=changed)))
            self.rejected(name, "Audit failed", check.compile_module, self.lean, self.lib, job, "Audit")
            assert "evidence drift" in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()

        def described(position: int, word: str, listed: int, omissions: str | None = None) -> None:
            said = omissions or f'[⟨("expect", {position}), .testExpectation .{word}⟩]'
            (job / "Forged.lean").write_text(
                "import Verify\nimport OmissionStatementV11\nopen OmissionStatementV11\n"
                f'example : describes Job.subject Job.model some {said} (.Projected ("expect", {listed}) []) = true := '
                "kernel_rfl%\n")
            check.compile_module(self.lean, self.lib, job, "Forged")

        described(3, "ok", 3)
        for name, args in [("forged place", (2, "ok", 2)), ("forged reason", (3, "deadlock", 3)),
                           ("unlisted omission", (3, "ok", 2)), ("no omission", (3, "ok", 3, "[]"))]:
            self.rejected(name, "Forged failed", described, *args)
            assert "(kernel)" in (job / "Forged.log").read_text(), (job / "Forged.log").read_text()

    def outcomes(self) -> None:
        run = self.run
        for _ in range(2):
            assert run(LOST, "one_proc", "verified-full") == dict(
                status="verified-full", engine="induction", semantics="v1.1")
        bad = run(LOST, "two_procs", "refuted")
        assert bad["states"] == 5 and bad["failure"] == SLOT and bad["semantics"] == "v1.1"
        # Fair reachability accounts for fairness and properties before asking for consent.
        scope = dict(omitted=[["expect", 5]], constraints=[], pending=[])
        denied = run(FAIR, "unfair_parking", "unverified")
        if not denied["reason"].startswith(CONSENT_REQUIRED) or denied["scope"] != scope:
            raise AssertionError(denied)
        parking = run(FAIR, "unfair_parking", "refuted", CONSENT)
        if parking["scope"] != scope:
            raise AssertionError(parking)
        demo = run(str(check.HERE.relative_to(ROOT) / "projected.spock"), "demo", "verified-full")
        assert "scope" not in demo and said_of(demo) == ["fair"], demo
        assert run(MEANING, "divided", "assumptions-checked")["omitted"] == []
        logged = "formal/experimental/f0/frontend/v11/controls/omitted.spock"
        for model, status in [("logged", "verified-full"), ("logged_bad", "refuted")]:
            checked = run(logged, model, status, keep_receipt=True)
            if (checked["status"] != status or checked["receipt"]["trace"] != checked["trace"]
                    or checked["trace"]["log"] != dict(position=4, names=["decode"])):
                raise AssertionError(checked)
        # A fairness request stays open, even when its neighbors can be decided.
        asked = run(FAIRNESS, "asked_fairness", "refuted", CONSENT)
        assert asked["failure"] == broken(3) and asked["scope"]["omitted"] == OPEN, asked
        assert [p["open"] for p in asked["temporal"]["properties"]] == [False, True, True], asked
        missing = run(FAIRNESS, "missing_fairness", "verified-projected", CONSENT)
        assert missing["scope"]["omitted"] == OPEN, missing
        assert [p["open"] for p in missing["temporal"]["properties"]] == [True, False], missing
        # Under a lower limit what the model states of its states is not inductive. The proposer finds its own.
        assert run("spock/specs/lock.spock", "two_procs", "verified-full",
                   "--experimental-source-limit", "1")["engine"] == "induction"
        declared = self.finite(dict(graph=self.graph("spock/specs/lock.spock"), model="two_procs", consent=False,
                                    limit=1, engine=PAST))
        assert declared["reason"].startswith("no symbolic certificate: "), declared
        assert run(LOST, "one_proc", "unverified",
                   SPOCK_SOURCE_TIMEOUT_MS="1")["reason"].startswith("resource timeout")

    def sources(self) -> None:
        run, home = self.run, self.home
        mutant = run(self.mutate("mutant.spock", LOST, ("self.reg[p] + 1", "self.reg[p] + 2")),
                     "one_proc", "refuted", cwd=home)
        assert mutant["failure"] == SLOT and mutant["states"] == 3
        # Neither filenames nor the review ledger select the engine or outcome.
        shutil.copyfile(ROOT / LOST, home / "unlisted.spock")
        copied = run("unlisted.spock", "two_procs", "refuted", cwd=home)
        assert copied["failure"] == SLOT and copied["states"] == 5
        (home / "new.spock").write_text(COUNTER.format(step="self.credit", bound="self.credit == 7"))
        assert run("new.spock", "counter", "verified-full", cwd=home)["semantics"] == "v1.1"
        ledger = (ROOT / "spock/examples/stock_ledger.spock").read_text()
        (home / "credit.spock").write_text(ledger.replace("expect = invariant(State::conservation);", ""))
        lost = run("credit.spock", "lost_unit", "refuted", CONSENT, cwd=home)
        assert lost["scope"] == dict(omitted=[], constraints=[], pending=[])
        assert lost["inductive"] == dict(position=6, names=["conservation", "nonnegative"])
        assert lost["failure"] == SLOT and lost["states"] == 3

    def engine_refusals(self) -> None:
        """No verdict on a model that `spock check` rejects, even where Lean has a proof."""
        # The build leaves action match guards out, and Lean reads them.
        self.place("guarded.spock", GUARDED)
        source, model, why = "guarded.spock", "counter", "action match guards"
        stock = subprocess.run([self.binary, "check", source, "--model", model], cwd=self.home, timeout=60,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        assert stock.returncode != 0 and why.encode() in stock.stdout, stock.stdout
        refused = self.run(source, model, "unverified", CONSENT, cwd=self.home)
        assert refused["reason"].startswith("engine refused: ") and why in refused["reason"]
        # Non-vacuity: without the engine's gate the Lean side does reach a verdict.
        behind = self.finite(dict(graph=self.graph(source, self.home), model=model, consent=True, limit=4200))
        assert behind["status"] in CLAIMS, behind
        print(model, "behind the gate:", behind["status"], flush=True)

    def ghosts(self) -> None:
        """A ghost field is state to the engine and to the claim: their states and traces are the same, and it decides
        the verdict. The goals of `covers`, which the same feature admits, are refused."""
        run, home = self.run, self.home
        safe = run(ESCROW, "conserved_escrow", "verified-full-constrained")
        assert safe["scope"]["omitted"] == [] and safe["scope"]["constraints"], safe
        leak = run(ESCROW, "leaked_fee", "refuted", CONSENT)
        assert leak["failure"] == SLOT and leak["states"] == 3
        # Without `expect` there is nothing to omit, and the violation is the same.
        source = self.mutate("unexpected.spock", ESCROW, ("    expect = invariant(State::conserved);\n", ""))
        unexpected = run(source, "leaked_fee", "refuted", cwd=home)
        assert unexpected["failure"] == SLOT and unexpected["states"] == 3
        assert unexpected["scope"]["omitted"] == [], unexpected
        # A deposit that no ghost records breaks the invariant, which reads nothing else that changed.
        source = self.mutate("unrecorded.spock", ESCROW,
                             ("#total_deposited: self.#total_deposited + amount,",
                              "#total_deposited: self.#total_deposited,"))
        assert run(source, "conserved_escrow", "refuted", cwd=home)["states"] == 2
        # States. The budget is below the closure, so only the engine's set can give the verdict: it is the closure
        # that Lean reads from the source, ghost values and all.
        certificate = self.exported(ESCROW, "conserved_escrow")["certificate"]
        nodes = certificate["nodes"]
        graph = self.graph(ESCROW)
        ask = lambda model, engine, limit: self.finite(  # noqa: E731
            dict(graph=graph, model=model, consent=True, limit=limit, engine=engine))
        states = lambda nodes: ask("conserved_escrow", dict(certificate=dict(certificate, nodes=nodes)), 4)  # noqa: E731
        assert len(nodes) > 4 and states([])["reason"] == UNTRIED
        assert states(nodes)["status"] == "verified-full-constrained"
        # One ghost value of one state is that of another state.
        values = lambda node: node["Struct"][1]  # noqa: E731
        assert all(len(values(n)) == 3 for n in nodes), nodes
        wrong = json.loads(json.dumps(nodes))
        values(wrong[-1])[1] = next(values(n)[1] for n in nodes if values(n)[1] != values(wrong[-1])[1])
        assert states(wrong)["reason"] == UNTRIED
        # Traces, likewise.
        report = self.report(ESCROW, "leaked_fee")
        trace = [step["state"] for step in report["trace"]]
        assert [set(s) for s in trace] == [{"held", "#total_deposited", "#total_released"}] * 3, trace
        assert ask("leaked_fee", None, 1)["reason"] == UNTRIED
        assert bare(ask("leaked_fee", report, 1)) == leak
        trace[1]["#total_deposited"] += 1
        assert ask("leaked_fee", report, 1)["reason"] == UNTRIED
        print("ghost states and traces agree", flush=True)
        # The loader of this build takes `covers`. Nothing searches its goals, and Lean has no reading of them.
        self.place("covers.spock", COVERS)
        why = "covers goals"
        stock = subprocess.run([self.binary, "check", "covers.spock", "--model", "m"], cwd=home, timeout=60,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        assert stock.returncode != 0 and why.encode() in stock.stdout, stock.stdout
        assert why in run("covers.spock", "m", "unverified", CONSENT, cwd=home)["reason"]
        behind = self.finite(dict(graph=self.graph("covers.spock", home), model="m", consent=True, limit=4200))
        assert behind["status"] == "unverified", behind

    def constraints(self) -> None:
        """A claim about a constrained model says so, in its status and in its statement."""
        run, home = self.run, self.home
        full = run(FRAMES, "bounded_telemetry", "verified-full-constrained")
        assert full == dict(status="verified-full-constrained", engine="finite",
                            semantics="v1.1", scope=FRAMES_SCOPE)
        drift = run(FRAMES, "unchecked_drift", "refuted", CONSENT)
        assert drift["failure"] == SLOT and drift["states"] == 3
        assert drift["scope"] == dict(FRAMES_SCOPE, omitted=[["expect", 4]])
        # The same machine with and without its constraint: two different claims.
        for name, line, status in [("free", "", "refuted"),
                                   ("held", "constraints = [State::low];", "verified-full-constrained"),
                                   ("shut", "constraints = [State::never];", "unverified")]:
            text = COUNTER.format(step="self.credit + 1", bound="self.credit <= 9")
            (home / f"{name}.spock").write_text(text.replace("deadlock = false;", line + "deadlock = false;"))
            result = run(f"{name}.spock", "counter", status, cwd=home)
            if name == "shut":
                assert result["reason"] == "engine refused: no initial state satisfies the constraints"
        # The constraint excludes a state that breaks the invariant. Only the prefix is admitted.
        text = COUNTER.format(step="self.credit + 1", bound="self.credit <= 8")
        (home / "hidden.spock").write_text(text.replace("deadlock = false;",
                                                        "constraints = [State::low];deadlock = false;"))
        hidden = run("hidden.spock", "counter", "refuted-at-excluded-successor", cwd=home)
        assert hidden["excluded_successor"]["trace"] == [dict(credit=n) for n in (7, 8, 9)], hidden
        # A constrained theorem cannot be published as anything else.
        job, inputs = self.job("constrained", FRAMES, "bounded_telemetry")
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full-constrained"
        packet = (job / "packet.json").read_text()
        for name, old, new, why in [
                ("dropped constraint", '[["constraints",2]]', "[]", "evidence drift"),
                ("other semantics", '"v1.1"', '"v1.0.1"', "unknown semantics v1.0.1")]:
            assert packet.count(old) == 1
            (job / "packet.json").write_text(packet.replace(old, new))
            self.rejected(name, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            assert why in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()
        pending = "(SourceStatementV11.pendingOf Job.subject Job.model)"
        for name, claim in [
                ("empty slot", f"SourceStatementV11.Claim Job.subject Job.model .Full [] {pending} .safe"),
                ("other slot", "SourceStatementV11.Claim Job.subject Job.model .Full "
                               f'[("constraints", 3)] {pending} .safe'),
                ("v1.1 Full", "F0.V11.Safe Job.subject Job.model .full"),
                ("v1.0.1 Full", f"SourceDraft.Claim Job.subject Job.model .Full [] {pending} .safe")]:
            (job / "Forged.lean").write_text(f"import Verify\nexample : {claim} := Job.verified\n")
            self.rejected(name, "Forged failed", check.compile_module, self.lean, self.lib, job, "Forged")
            assert "type mismatch" in (job / "Forged.log").read_text().lower()

    def hints(self) -> None:
        """An outside certificate is replayed instead of a search, and never believed."""
        def hinted(name: str, data: object, model: str, status: str, source: str = LOST, *args: str) -> dict:
            path = self.home / f"{name}.json"
            path.write_text(data if isinstance(data, str) else json.dumps(data))
            return self.run(source, model, status, HINT, str(path), *args)

        safe, bad = (json.loads((self.job(f"hint-{m}", LOST, m)[0] / "cert.json").read_text())
                     for m in ("one_proc", "two_procs"))
        # A search of one state cannot find either, so the hint is what was replayed.
        limit = ("--experimental-source-limit", "1")
        shuffled = dict(safe, states=safe["states"][::-1])
        for name, data in (("closure", safe), ("shuffled", shuffled)):
            hinted(name, data, "one_proc", "verified-full", LOST, *limit)
        trace = hinted("trace", bad, "two_procs", "refuted", LOST, *limit)
        assert trace["states"] == 5 and trace["failure"] == SLOT
        # A hint is divided among processes like the closure of a search.
        large = json.loads((self.job("hint-large", PHASES, "three_rms")[0] / "cert.json").read_text())
        hinted("large", large, "three_rms", "verified-full", PHASES, *limit)
        states, tail = safe["states"], bad["states"]
        altered = json.loads(json.dumps(states).replace("0", "7"))
        for name, data, model in [
                ("missing state", dict(safe, states=states[1:]), "one_proc"),
                ("altered state", dict(safe, states=altered), "one_proc"),
                ("unsafe closure", dict(bad, failure=None), "two_procs"),
                ("cut trace", dict(bad, states=tail[:-1]), "two_procs"),
                ("skipped step", dict(bad, states=tail[:2] + tail[3:]), "two_procs"),
                ("early failure", dict(bad, states=tail[1:]), "two_procs"),
                ("other failure", dict(bad, failure=["deadlock"]), "two_procs"),
                ("false alarm", dict(safe, failure=["false", 0], states=states[:1]), "one_proc")]:
            assert hinted(name, data, model, "unverified")["reason"] == "hint rejected: no proof"
        for name, data, why in [
                ("model", dict(safe, model="two_procs"), "another model"),
                ("policy", dict(safe, policy="canonical-finite/1"), "certificate policy"),
                ("empty", dict(safe, states=[]), "no states"),
                ("shape", dict(safe, states=["x"]), "value"),
                ("syntax", "{", "EOF"), ("null", "null", "not an object")]:
            reason = hinted(name, data, "one_proc", "unverified")["reason"]
            assert reason.startswith("hint rejected: ") and why in reason, reason
        # The certificate of a model with constraints, and the engine's own report, work the same way.
        framed = json.loads((self.job("hint-frames", FRAMES, "bounded_telemetry")[0] / "cert.json").read_text())
        hinted("framed", framed, "bounded_telemetry", "verified-full-constrained", FRAMES, *limit)
        assert hinted("unframed", dict(framed, states=framed["states"][1:]), "bounded_telemetry",
                      "unverified", FRAMES)["reason"] == "hint rejected: no proof"
        report = self.report(LOST, "two_procs")
        assert hinted("report", report, "two_procs", "refuted", LOST, *limit)["states"] == 5
        for name, trace in [("cut report", report["trace"][:-1]), ("empty report", []),
                            ("skipped report", report["trace"][:1] + report["trace"][2:])]:
            assert hinted(name, dict(report, trace=trace), "two_procs", "unverified")["reason"].startswith(
                "hint rejected: ")
        # No hint stands in for the engine: the build leaves action match guards out.
        self.place("hint-guarded.spock", GUARDED)
        path = self.home / "behind.json"
        path.write_text(json.dumps(dict(safe, model="counter")))
        refused = self.run("hint-guarded.spock", "counter", "unverified", HINT, str(path), cwd=self.home)
        assert refused["reason"].startswith("engine refused: "), refused

    def engine_traces(self) -> None:
        """The engine's trace is only a proposal. Lean replays it, or searches as if it had none."""
        # The search alone gives up on this model.
        graph, model = self.graph(HARDEST), "five_three_three"
        ask = lambda engine, limit=300: self.finite(  # noqa: E731
            dict(graph=graph, model=model, consent=True, limit=limit, engine=engine))
        assert ask(None)["reason"] == UNTRIED
        found = self.run(HARDEST, model, "refuted", "--experimental-source-limit", "300")
        assert found["failure"] == SLOT and found["states"] == 12
        report = self.report(HARDEST, model)
        assert bare(ask(report)) == found
        # The engine's verdict is not read. Only a real trace counts.
        assert bare(ask(dict(trace=report["trace"], outcome=dict(kind="ok")))) == found
        steps = report["trace"]
        for name, trace in [("cut", steps[:-1]), ("skipped", steps[:3] + steps[4:]), ("headless", steps[1:]),
                            ("empty", []), ("shapeless", [dict(state=7)])]:
            assert ask(dict(report, trace=trace))["reason"] == UNTRIED, name
            print("engine trace", name, "ignored", flush=True)
        # Skip the proposal's own check. The kernel must reject the same cut trace.
        job, inputs = self.job("engine-forged", HARDEST, model, engine=report)
        cert = json.loads((job / "cert.json").read_text())
        (job / "cert.json").write_text(json.dumps(dict(cert, states=cert["states"][:3] + cert["states"][4:])))
        # In one piece, however slow the host was. `spans` divides it.
        plan = json.loads((job / "plan.json").read_text())
        (job / "plan.json").write_text(json.dumps(dict(plan, ms=0)))
        self.rejected("forged engine trace", "Verify failed", check.prove, self.lean, self.lib, job, inputs)
        assert "(kernel)" in (job / "Verify.log").read_text()

    def recompiled(self, name: str, job: Path, module: str, old: str, new: str, why: str) -> None:
        """Edit one module of a proved job. Lean must refuse it, for the reason given."""
        file = job / f"{module}.lean"
        text = file.read_text()
        assert text.count(old) >= 1, (name, old)
        file.write_text(text.replace(old, new, 1))
        (job / f"{module}.olean").unlink()
        self.rejected(name, f"{module} failed", check.compile_module, self.lean, self.lib, job, module)
        log = (job / f"{module}.log").read_text()
        assert why in log, (name, log[:2000])
        file.write_text(text)
        check.compile_module(self.lean, self.lib, job, module)

    def detour(self, job: Path, inputs: dict, module: str, theorem: str, inspect) -> None:
        """Prove the same claim by a copy of `theorem` under another name. The kernel takes it. Only the list
        of what a route must go through refuses it."""
        verify = (job / "Verify.lean").read_text()
        source = (HINTS / f"{module}.lean").read_text()
        copy = source[source.index(f"theorem {theorem} {{"):]
        copy = copy[:min(at for end in ("\n\n/-", "\n\nend ", "\n\ntheorem ") if (at := copy.find(end)) > 0)]
        copy = re.sub(r"(?<!\.)\btable\b", "table_", copy)  # a keyword here, by `V11Slice`
        at = verify.index("theorem verified")
        assert verify.count(f"(Sym.{theorem} hint", at) == 1, verify[at:]
        text = (f"{verify[:at]}end Job\nnamespace F0.V11.Sym\n{copy.replace(f'theorem {theorem} ', 'theorem copied ', 1)}\n"
                "end F0.V11.Sym\nnamespace Job\nopen F0.V11 SourceStatementV11 F0.V11.Sym F0.V11.Loads\n"
                + verify[at:].replace(f"(Sym.{theorem} hint", "(Sym.copied hint"))
        (job / "Verify.lean").write_text(text)
        inputs["Verify.lean"] = text.encode()
        check.compile_module(self.lean, self.lib, job, "Verify")
        self.rejected(f"a copy of Sym.{theorem}", "Audit failed", inspect)
        assert f"missing proof dependency F0.V11.Sym.{theorem}" in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()
        (job / "Verify.lean").write_text(verify)
        inputs["Verify.lean"] = verify.encode()
        check.compile_module(self.lean, self.lib, job, "Verify")

    def slots(self) -> None:
        """A closure by slot: every slot, slice and import that the proof rests on, broken in turn."""
        job, inputs = self.job("slots", PHASES, "three_rms")
        plan = json.loads((job / "plan.json").read_text())
        assert plan["route"] == "slots" and plan["states"] > 256, plan
        (job / "plan.json").write_text(json.dumps(dict(plan, depth=2)))
        check.prove(self.lean, self.lib, job, inputs)
        inspect = lambda: check.inspect_job(self.lean, self.lib, job, inputs)  # noqa: E731
        assert inspect()["status"] in ("verified-full", "verified-projected")
        (job / "audited.json").unlink()

        # Wrong slots. The kernel, not a reader of the file, must refuse each.
        hints = json.loads((job / "slots_01.json").read_text())
        at = next(i for i, ns in enumerate(hints["slots"]) if len(set(ns)) > 1)
        first, other = hints["slots"][at][0], next(n for n in hints["slots"][at] if n != hints["slots"][at][0])
        for name, row in [("another slot", [other, *hints["slots"][at][1:]]), ("slot past the table", [
                10 ** 6, *hints["slots"][at][1:]]), ("slot missing", hints["slots"][at][1:]),
                ("slot too many", [*hints["slots"][at], first]), ("no slots", [])]:
            rows = [*hints["slots"][:at], row, *hints["slots"][at + 1:]]
            (job / "slots_01.json").write_text(json.dumps(dict(hints, slots=rows)))
            (job / "Part01.olean").unlink(missing_ok=True)
            self.rejected(name, "Part01 failed", check.compile_module, self.lean, self.lib, job, "Part01")
            assert "(kernel)" in (job / "Part01.log").read_text(), (job / "Part01.log").read_text()
        (job / "slots_01.json").write_text(json.dumps(hints))
        check.compile_module(self.lean, self.lib, job, "Part01")

        # Slices. Verify must have all of them, each in its own place.
        self.recompiled("missing slice", job, "Verify", "import Part10\n", "", "c_10")
        self.recompiled("repeated slice", job, "Verify", "Covered.node c_00 s_0 c_01",
                        "Covered.node c_00 s_0 c_00", "mismatch")
        self.recompiled("missing separator", job, "Verify", "Covered.node c_00 s_0 c_01",
                        "Covered.node c_00 s_1 c_01", "mismatch")

        # The module that writes hints may not be under the proof, used or not.
        verify = (job / "Verify.lean").read_text()
        for name, text, why in [
                ("hint module imported", "import V11Hint\n" + verify, "second reader or search under"),
                ("hint function used", "import V11Hint\n" + verify.replace(
                    "  claim (coverage", "  have _ := F0.V11.Hint.number\n  claim (coverage"), "search 1/3")]:
            assert text != verify
            (job / "Verify.lean").write_text(text)
            inputs["Verify.lean"] = text.encode()
            check.compile_module(self.lean, self.lib, job, "Verify")
            self.rejected(name, "Audit failed", inspect)
            assert why in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()
            assert not (job / "audited.json").exists()

        # The same statement by the other theorem is no substitute, whatever the plan says.
        job, inputs = self.job("slots-whole", PHASES, "three_rms")
        (job / "plan.json").write_text(json.dumps(dict(plan, route="whole")))
        check.prove(self.lean, self.lib, job, inputs)
        self.rejected("other route", "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
        assert "missing proof dependency F0.V11.Fast.safe" in (job / "Audit.log").read_text()

        # A single-target slice still owes the last transition, even when
        # a shortened hint would keep the slice in the same reduction.
        text = COUNTER.format(step="if self.credit < 71 { self.credit + 1 } else { 7 }", bound="self.credit <= 71")
        self.place("cycle.spock", text)
        job, inputs = self.job("cycle-slots", "cycle.spock", "counter", self.home)
        plan = json.loads((job / "plan.json").read_bytes())
        assert plan["route"] == "slots" and plan["states"] == 65, plan
        (job / "plan.json").write_text(json.dumps(dict(plan, depth=2)))
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        file = job / "slots_00.json"
        hints = json.loads(file.read_bytes())
        assert len(hints["slots"]) == 16 and all(len(row) == 1 for row in hints["slots"])
        hints["slots"][-1] = []
        file.write_text(json.dumps(hints))
        (job / "Part00.olean").unlink()
        self.rejected("last single successor missing", "Part00 failed", check.compile_module,
                      self.lean, self.lib, job, "Part00")
        assert "(kernel)" in (job / "Part00.log").read_text()

    def held_slots(self) -> None:
        """The same within constraints, where slot 0 says that they rightly stop a step."""
        text = COUNTER.format(step="if self.credit < 90 { self.credit + 1 } else { 7 }", bound="self.credit <= 71")
        (self.home / "long.spock").write_text(text.replace("<= 8", "<= 70").replace(
            "deadlock = false;", "constraints = [State::low];deadlock = false;"))
        job, inputs = self.job("held-slots", "long.spock", "counter", self.home)
        plan = json.loads((job / "plan.json").read_text())
        assert plan["route"] == "slotsC" and plan["states"] == 64 and plan["constrained"], plan
        # The constrained table names even its leaves. A slow sample
        # should let the last separator run apart from its neighbours.
        (job / "Deep.lean").write_text("import Select\nrun_cmd do\n"
                                       '  let c ← F0.V11.certificate "cert.json"\n' + CERTIFY + "(10 ^ 12)\n")
        check.compile_module(self.lean, self.lib, job, "Deep")
        deep = json.loads((job / "plan.json").read_text())
        assert deep["depth"] == 6, deep
        (job / "plan.json").write_text(json.dumps(dict(plan, depth=1, ms=10**12)))
        (job / "cert.json").read_text()
        check.prove(self.lean, self.lib, job, inputs)
        inspect = lambda: check.inspect_job(self.lean, self.lib, job, inputs)  # noqa: E731
        assert inspect()["status"] == "verified-full-constrained"
        # The first half has no excluded successor, even at the separator.
        # The slice still proves closure, without compiling empty action blocks.
        parts = sorted(p.stem for p in job.glob("Part0*.olean"))
        assert parts == ["Part0"], parts
        first = json.loads((job / "slots_0.json").read_bytes())
        assert first["after"], first
        (job / "missing.json").write_text(json.dumps(dict(first, after=[])))
        self.recompiled("missing in-table separator target", job, "Part0", "slots_0.json", "missing.json", "(kernel)")
        (job / "audited.json").unlink()
        hints = json.loads((job / "slots_1.json").read_text())
        assert hints["slots"][-1] == [0] and hints["slots"][0] != [0], hints
        for name, at, row in [("a step said to be excluded that is not", 0, [0]),
                              ("a missing successor between two subtrees", 3, []),
                              ("an excluded step sent to a state of the table", -1, hints["slots"][0]),
                              ("another slot within constraints", 0, hints["slots"][1])]:
            rows = list(hints["slots"])
            rows[at] = row
            (job / "slots_1.json").write_text(json.dumps(dict(hints, slots=rows)))
            (job / "Part1.olean").unlink(missing_ok=True)
            self.rejected(name, "Part1 failed", check.compile_module, self.lean, self.lib, job, "Part1")
            assert "(kernel)" in (job / "Part1.log").read_text(), (job / "Part1.log").read_text()
        (job / "slots_1.json").write_text(json.dumps(hints))
        check.compile_module(self.lean, self.lib, job, "Part1")
        self.recompiled("missing constrained slice", job, "Verify", "import Part1\n", "", "c_1")
        starts = (job / "starts.json").read_text()
        (job / "starts.json").write_text("[0]")
        (job / "Verify.olean").unlink()
        self.rejected("a start said to be excluded", "Verify failed", check.compile_module, self.lean, self.lib, job,
                      "Verify")
        (job / "starts.json").write_text(starts)
        # A search tree proves the same statement. The route does not allow it.
        job, inputs = self.job("held-whole", "long.spock", "counter", self.home)
        (job / "plan.json").write_text(json.dumps(dict(plan, route="whole")))
        check.prove(self.lean, self.lib, job, inputs)
        self.rejected("whole where slots apply", "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
        assert "missing proof dependency F0.V11.FastC.safe" in (job / "Audit.log").read_text()

        # Both ends of a large choice give a step, even though the last
        # target is outside the table. A prefix alone cannot close the proof.
        wide = COUNTER.replace("Self {{ ..self, credit: {step} }}", """any i in 0..131 {{
            require i == 0 || i == 7 || i == 130;
            Self {{ ..self, credit: if i == 0 {{ self.credit + 1 }} else {{ i + 69 }} }}
        }}""").replace("<= 8", "<= 70").format(bound="self.credit <= 199")
        (self.home / "wide.spock").write_text(wide.replace(
            "deadlock = false;", "constraints = [State::low];deadlock = false;"))
        job, inputs = self.job("wide-slots", "wide.spock", "counter", self.home)
        plan = json.loads((job / "plan.json").read_text())
        assert plan["route"] == "slotsC" and plan["states"] == 64, plan
        (job / "plan.json").write_text(json.dumps(dict(plan, depth=1, ms=10**12)))
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full-constrained"
        self.recompiled("missing last action block", job, "Part0", "import Part0bb\n", "", "unknown constant")
        path = job / "slots_0.json"
        hints = json.loads(path.read_text())
        assert len(hints["slots"][0]) == 3 and hints["slots"][0][1:] == [0, 0]
        hints["slots"][0].pop()
        path.write_text(json.dumps(hints))
        (job / "Part0.olean").unlink()
        self.rejected("missing final choice", "Part0 failed", check.compile_module, self.lean, self.lib, job, "Part0")
        assert "(kernel)" in (job / "Part0.log").read_text()

    def held_spans(self) -> None:
        """A constrained trace in spans. The constraints must admit every state of it."""
        text = COUNTER.format(step="self.credit + 1", bound="self.credit <= 10").replace("<= 8", "<= {}")
        text = text.replace("deadlock = false;", "constraints = [State::low];deadlock = false;")
        for name, low in (("reached", 11), ("stopped", 9)):
            (self.home / f"{name}.spock").write_text(text.replace("{}", str(low)))
        found = self.run("reached.spock", "counter", "refuted", cwd=self.home)
        assert found["states"] == 5 and found["scope"]["constraints"] == [["constraints", 3]], found
        report = subprocess.run([self.binary, "check", "reached.spock", "--model", "counter", "--json", "--no-cache"],
                                cwd=self.home, stdout=subprocess.PIPE, timeout=60)
        engine = json.loads(report.stdout)
        job, inputs = self.job("held-spans", "reached.spock", "counter", self.home, engine=engine)
        plan = json.loads((job / "plan.json").read_text())
        assert plan["route"] == "spansC" and plan["states"] == 5, plan
        (job / "plan.json").write_text(json.dumps(dict(plan, ms=2 * check.SPAN_SECONDS / check.KERNEL_RATE)))
        check.prove(self.lean, self.lib, job, inputs)
        assert len(list(job.glob("Part*.olean"))) == 2
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "refuted"
        assert "F0.V11.replayedC" not in (job / "Audit.log").read_text()
        self.recompiled("repeated constrained span", job, "Verify", "span0 span1", "span0 span0", "mismatch")
        # The same trace where the constraint stops it. It is one of the raw model, and no counterexample.
        behind = self.finite(dict(graph=self.graph("stopped.spock", self.home), model="counter", consent=True,
                                  limit=4200, engine=engine))
        assert behind["status"] != "refuted", behind
        other, inputs = self.job("stopped", "stopped.spock", "counter", self.home, propose=False)
        for file in ("cert.json", "plan.json", "packet.json"):
            shutil.copyfile(job / file, other / file)
        (other / "plan.json").write_text(json.dumps(plan | dict(ms=0)))
        self.rejected("a trace that a constraint stops", "Verify failed", check.prove, self.lean, self.lib, other, inputs)
        assert "(kernel)" in (other / "Verify.log").read_text(), (other / "Verify.log").read_text()

    def spans(self) -> None:
        """A trace in spans: they must cover every step, and each step must be one of the model."""
        def divided(name: str) -> tuple[Path, dict]:
            job, inputs = self.job(name, HARDEST, "five_three_three", engine=self.report(HARDEST, "five_three_three"))
            plan = json.loads((job / "plan.json").read_text())
            assert plan["route"] == "spans" and plan["states"] == 12, plan
            (job / "plan.json").write_text(json.dumps(dict(plan, ms=3 * check.SPAN_SECONDS / check.KERNEL_RATE)))
            return job, inputs

        job, inputs = divided("spans")
        check.prove(self.lean, self.lib, job, inputs)
        assert len(list(job.glob("Part*.olean"))) == 3
        result = check.inspect_job(self.lean, self.lib, job, inputs)
        assert result["status"] == "refuted" and result["states"] == 12
        self.recompiled("missing span", job, "Verify", "import Part1\n", "", "span1")
        self.recompiled("repeated span", job, "Verify", "span0 span1", "span0 span0", "mismatch")
        self.recompiled("short span", job, "Part1", "placesOf% 3 4", "placesOf% 3 3", "mismatch")
        self.recompiled("other place", job, "Part1", "placesOf% 3 4", "[90, 90, 90, 90]", "(kernel)")
        job, inputs = divided("spans-skipped")
        cert = json.loads((job / "cert.json").read_text())
        (job / "cert.json").write_text(json.dumps(dict(cert, states=cert["states"][:5] + cert["states"][6:] +
                                                       cert["states"][-1:])))
        try:
            check.prove(self.lean, self.lib, job, inputs)
        except check.Refusal as error:
            assert re.fullmatch(r"(Part\d+|Verify) failed", str(error)), error
            print("skipped step rejected:", error, flush=True)
        else:
            raise AssertionError("skipped step")

    def state_sets(self) -> None:
        """The engine's state set is only a proposal. Lean replays it, or searches as if it had none."""
        engine = self.exported(PHASES, "three_rms")
        nodes = engine["certificate"]["nodes"]
        graph = self.graph(PHASES)
        ask = lambda nodes: self.finite(dict(  # noqa: E731
            graph=graph, model="three_rms", consent=True, limit=100, engine=dict(certificate=dict(nodes=nodes))))
        # The budget is below the closure, so only the engine's set can give a verdict.
        assert len(nodes) > 256
        assert ask([])["reason"] == UNTRIED
        assert ask(nodes)["status"] in ("verified-full", "verified-projected")
        assert ask(nodes[::-1])["status"] in ("verified-full", "verified-projected")
        # The same state with one other constructor, still well formed.
        other = re.sub(r'("Atom": \[\d+, )(\d+)', lambda m: m[1] + ("0" if m[2] != "0" else "1"),
                       json.dumps(nodes[-1]), count=1)
        assert json.loads(other) != nodes[-1]
        for name, changed in [("first state missing", nodes[1:]), ("last state missing", nodes[:-1]),
                              ("one state twice", [*nodes[:-1], nodes[0]]), ("shapeless", [*nodes, 7]),
                              ("altered", [*nodes[:-1], json.loads(other)])]:
            assert ask(changed)["reason"] == UNTRIED, name
            print("engine states,", name, "ignored", flush=True)
        # A set in one slice gets its hints inside the proposal. A time estimate of zero forces that.
        # It must end like a set whose hints are made elsewhere, or no search would follow.
        job, _ = self.job("one-slice", BARRIER, "six")
        cert = json.loads((job / "cert.json").read_text())
        (job / "cert.json").write_text(json.dumps(dict(cert, states=cert["states"][1:])))
        (job / "One.lean").write_text("import Select\nrun_cmd do\n  let c \u2190 F0.V11.certificate \"cert.json\"\n"
                                      + CERTIFY + "0\n")
        self.rejected("incomplete set in one slice", "One failed", check.compile_module, self.lean, self.lib, job, "One")
        assert (job / "refusal").exists() and check.UNPROVED.fullmatch((job / "refusal").read_text())
        # A slow sample asks for the deepest split. The table has a name for each of its slices only
        # while the tree above them holds more than one grain.
        job, inputs = self.job("deepest", QUORUM, "supermajority_intersects")
        (job / "Deep.lean").write_text("""import Select
open F0.V11.Fast in
run_cmd do
  for n in List.range' 33 (131073 - 32) do
    let depth := Select.depthFor n (10 ^ 12)
    unless depth == 0 || (n + 1) / 2 ^ (depth - 1) - 1 > grain do
      throwError "{n} states do not fill {depth} levels"
  let c ← F0.V11.certificate "cert.json"
""" + CERTIFY + "(10 ^ 12)\n")
        check.compile_module(self.lean, self.lib, job, "Deep")
        assert json.loads((job / "plan.json").read_text())["depth"] == 4
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        print("deepest split proved", flush=True)

    def constrained_sets(self) -> None:
        """The engine's set for a constrained model has the states that the constraints admit, and says so."""
        text = COUNTER.format(step="self.credit + 1", bound="self.credit <= 12").replace(
            "deadlock = false;", "constraints = [State::low];deadlock = false;")
        (self.home / "bounded.spock").write_text(text)
        (self.home / "unbounded.spock").write_text(text.replace("constraints = [State::low];", "").replace(
            "credit: self.credit + 1", "credit: if self.credit < 12 { self.credit + 1 } else { 12 }"))
        held = self.exported("bounded.spock", "counter", cwd=self.home)["certificate"]
        free = self.exported("unbounded.spock", "counter", cwd=self.home)["certificate"]
        assert (held["constrained"], len(held["nodes"])) == (True, 2), held
        assert (free["constrained"], len(free["nodes"])) == (False, 6), free
        graph = self.graph("bounded.spock", self.home)
        # A budget of one state, so only the engine's set can give a verdict.
        ask = lambda **edit: self.finite(dict(  # noqa: E731
            graph=graph, model="counter", consent=True, limit=1, engine=dict(certificate=dict(held, **edit))))
        first = held["nodes"][0]
        earlier = json.loads(json.dumps(first).replace("7", "6"))
        assert earlier != first
        for name, edit in [("as exported", {}), ("reordered", dict(nodes=held["nodes"][::-1])),
                           ("with an unreachable state that is closed and clean", dict(nodes=[earlier, *held["nodes"]]))]:
            assert ask(**edit)["status"] == "verified-full-constrained", name
            print("constrained states,", name, "accepted", flush=True)
        for name, edit in [("one state removed", dict(nodes=held["nodes"][:1])),
                           ("the start removed", dict(nodes=held["nodes"][1:])),
                           ("the unconstrained model's set", dict(nodes=free["nodes"])),
                           ("the unconstrained model's set and flag", free),
                           ("called unconstrained", dict(constrained=False)),
                           ("no flag", dict(constrained=None))]:
            assert ask(**edit)["reason"] == UNTRIED, name
            print("constrained states,", name, "ignored", flush=True)
        # An unconstrained model takes no set that says it is constrained.
        asked = self.finite(dict(graph=self.graph("unbounded.spock", self.home), model="counter", consent=True,
                                 limit=1, engine=dict(certificate=dict(free, constrained=True))))
        assert asked["reason"] == UNTRIED, asked

    def large_closure(self) -> None:
        """Past both old thresholds, carry a real closure through selection. Stop before kernel replay."""
        count = 131_073
        self.place("large.spock", (ROOT / CAPPED).read_text().replace("N = 2000;", f"N = {count};"))
        request = self.sent("large.spock", "at_cap", "--experimental-source-limit", str(count), cwd=self.home)
        assert request["limit"] == count
        assert len(request["engine"]["certificate"]["nodes"]) == count
        job = self.home / "large-closure"
        job.mkdir()
        inputs = check.stage(job, request)
        check.propose(self.lean, self.lib, job, inputs)
        assert len(json.loads((job / "cert.json").read_bytes())["states"]) == count

    def cap(self) -> None:
        """10,000 states are replayed and 10,001 are not, at each way in, unless the user asks for more."""
        limit, home, default, raised = "--experimental-source-limit", self.home, 10_000, 100_001
        text = (ROOT / CAPPED).read_text()
        assert (text.count("const N = 2000;"), text.count("const N = 2001;")) == (2, 2)
        self.place("cap.spock", text.replace("N = 2000;", f"N = {default};").replace("N = 2001;", f"N = {default + 1};"))
        run = lambda *args: self.run("cap.spock", *args, cwd=home)  # noqa: E731
        kinds = [("", "verified-full"), ("held_", "verified-full-constrained"), ("steady_", "verified-full"),
                 ("mapped_", "verified-full")]
        for kind, status in kinds:
            assert run(f"{kind}at_cap", status)["engine"] == "finite"
        for kind, _ in kinds:
            for args in ((), (limit, str(default))):
                # One attempt by induction is what is left. It says why it has no proof, and how to ask for a replay.
                why = run(f"{kind}past_cap", "unverified", *args)["reason"]
                assert why.startswith("no symbolic certificate: "), (kind, args, why)
                assert why.endswith(f"more than {default} (raise --experimental-source-limit to try a larger closure)"), why
        # Whoever asks for one more gets it, and a lower limit is one as well.
        assert run("past_cap", "verified-full", limit, str(default + 1))["engine"] == "finite"
        why = run("at_cap", "unverified", limit, str(default - 1))["reason"]
        assert why.startswith("no symbolic certificate: ") and f"more than {default - 1} " in why, why
        for asked in ("0", str(2 ** 64)):
            refused = subprocess.run([self.binary, "check", "cap.spock", "--model", "at_cap",
                                      "--experimental-source-certificate", limit, asked], cwd=home, capture_output=True)
            assert refused.returncode == 2 and not refused.stdout and b"--experimental-source-limit" in refused.stderr, refused
        found = self.exported("cap.spock", "at_cap", cwd=home)
        nodes = found["certificate"]["nodes"]
        assert len(nodes) == default
        assert self.exported("cap.spock", "past_cap", cwd=home) == {"large": True}
        # Past the binary, a request can hand over more states than it asks for. The set is dropped, and so it is if the
        # request asks for a few.
        graph = self.graph("cap.spock", home)
        extra = json.loads(json.dumps(nodes[0]).replace("0", str(default)))
        assert extra not in nodes
        for kind, _ in kinds:
            asked = self.finite(dict(graph=graph, model=f"{kind}past_cap", consent=True, limit=1,
                                     engine=dict(certificate=dict(nodes=[*nodes, extra], constrained=kind == "held_"))))
            assert asked["reason"] == UNTRIED, (kind, asked)
        # Without the set, Lean would search, and the 4,200 states that a job here asks for are too few.
        job, _ = self.job("at-cap", "cap.spock", "at_cap", home, engine=found)
        cert = json.loads((job / "cert.json").read_text())
        zero = json.dumps(next(s for s in cert["states"] if s["a"] == [0, 0]))
        states = [json.loads(zero.replace("[0, 0]", f"[{n}, {n}]")) for n in range(raised + 1)]
        assert len(cert["states"]) == default
        assert {json.dumps(s) for s in cert["states"]} == {json.dumps(s) for s in states[:default]}

        def hinted(model: str, data: dict, status: str, *args: str) -> dict:
            file = home / f"cap-{model}.json"
            file.write_text(json.dumps(dict(data, model=model)))
            return run(model, status, HINT, str(file), *args)
        # A certificate from outside has the same limits, also one of a failing step or request, which is no closure.
        hinted("at_cap", dict(cert, states=states[:default]), "verified-full", limit, "1")
        for model, failure in [("past_cap", {}), ("held_past_cap", {}), ("steady_past_cap", dict(step=["false", 0])),
                               ("mapped_past_cap", dict(refinement=["step", 4, 0]))]:
            data = dict(failure, policy=cert["policy"]) if failure else cert
            for count, args in [(default + 1, ()), (raised + 1, (limit, str(raised)))]:
                found = hinted(model, dict(data, states=states[:count]), "unverified", *args)
                # A model past the default also gets the advice.
                assert found["reason"].split("; ")[0] == "hint rejected: too many states", (model, count, found)
        # The last gate, which every closure passes on its way to the kernel. The job asks for 4,200 states, and then for
        # one fewer than the larger set has.
        job, _ = self.job("over-cap", "cap.spock", "past_cap", home, propose=False)
        for name, count, asked in [("Over", default + 1, None), ("Beyond", raised + 1, raised)]:
            (job / "over.json").write_text(json.dumps(dict(cert, model="past_cap", states=states[:count])))
            if asked:
                (job / "limit").write_text(str(asked))
            (job / f"{name}.lean").write_text("""import Select
run_cmd do
  let c ← F0.V11.certificate "over.json"
  unless c.states.length == COUNT do throwError "length"
""".replace("COUNT", str(count)) + CERTIFY + "0\n")
            self.rejected(f"closure of {count} states", f"{name} failed", check.compile_module, self.lean, self.lib, job, name)
            assert (job / "refusal").read_text() == "limit: state count" and not (job / "cert.json").exists()
            (job / "refusal").unlink()

    def limits(self) -> None:
        """A run that reaches its limit of time or memory proves nothing, wherever it is, and leaves no process and no
        file. With a higher limit the same run proves the model."""
        tmp = self.home / "limits"
        tmp.mkdir()

        def below(root: int) -> dict[int, str]:
            """Every process that this one started, directly or not, with the time when it began."""
            table = subprocess.run(["ps", "-A", "-o", "pid=,ppid=,lstart="], capture_output=True, text=True, check=True).stdout
            rows = [line.split(None, 2) for line in table.splitlines()]
            found, todo = {}, [str(root)]
            while todo:
                parent = todo.pop()
                for pid, of, began in rows:
                    if of == parent and int(pid) not in found:
                        found[int(pid)] = began.strip()
                        todo.append(pid)
            return found

        def own(pid: int) -> int:
            """The bytes of a process that no file has, read here again so that the binary's figure is not the judge of itself."""
            if sys.platform == "darwin":
                info = (ctypes.c_uint64 * 64)()
                done = ctypes.CDLL(None).proc_pid_rusage(pid, 2, info)
                return 0 if done else info[9]
            try:
                status = Path(f"/proc/{pid}/status").read_text()
            except OSError:
                return 0
            return sum(int(size) << 10 for size in re.findall(r"^(?:RssAnon|RssShmem|VmSwap):\s*(\d+) kB$", status, re.M))

        sizes: list[tuple[float, int, int]] = []

        def watched(*args: str, end: signal.Signals | None = None, of: tuple[str, str] = (CAPPED, "at_cap")) -> tuple[int, bytes, float, set[str]]:
            """The exit code, the output, the time, and what the run started. `end` goes to the binary once Lean runs. `sizes`
            gets the memory of the run at each look, and what the binary and check.py have of it."""
            begun, seen, names = perf_counter(), {}, set()
            sizes.clear()
            process = subprocess.Popen([self.binary, "check", of[0], "--model", of[1], "--experimental-source-certificate",
                                        *args], cwd=ROOT, env=dict(os.environ, TMPDIR=str(tmp)), stdout=subprocess.PIPE)
            while process.poll() is None:
                now = below(process.pid)
                seen |= now
                sizes.append((perf_counter(), sum(map(own, [process.pid, *now])), sum(map(own, [process.pid, *list(now)[:1]]))))
                if now:
                    said = subprocess.run(["ps", "-o", "comm=", "-p", ",".join(map(str, now))], capture_output=True, text=True)
                    names |= {Path(line.strip()).name for line in said.stdout.splitlines()}
                if end and "lean" in names:
                    process.send_signal(end)
                    end = None
                sleep(0.1)
            took, out = perf_counter() - begun, process.stdout.read()
            # Only a binary that was killed needs a moment, until check.py sees that it has lost its parent.
            deadline = perf_counter() + (10 if process.returncode == -signal.SIGKILL else 1)
            while left := [pid for pid, began in seen.items() if (row := subprocess.run(
                    ["ps", "-o", "stat=,lstart=", "-p", str(pid)], capture_output=True, text=True).stdout.split(None, 1))
                    and not row[0].startswith("Z") and row[1].strip() == began]:
                assert perf_counter() < deadline, (args, left)
                sleep(0.1)
            # 64 MB can be too little for the binary itself, before it starts anything.
            assert seen or args == (MEMORY, "64M"), args
            if process.returncode != -signal.SIGKILL:
                assert not list(tmp.iterdir()), (args, list(tmp.iterdir()))
            return process.returncode, out, took, names

        # With room, the run ends with a proof, and it takes longer than any limit below.
        # The first one builds the library and the writer, whose time does not count.
        self.run(CAPPED, "at_cap", "verified-full")
        whole = perf_counter()
        assert self.run(CAPPED, "at_cap", "verified-full")["engine"] == "finite"
        whole = perf_counter() - whole
        assert whole > 4, whole
        reached = set()
        for args, why in [*(((SECONDS, str(n)), f"{n} seconds ({SECONDS}") for n in sorted({1, 2, int(whole / 2)})),
                          ((MEMORY, "64M"), f"64 MB of memory ({MEMORY}")]:
            code, out, took, names = watched(*args)
            assert code == 15 and json.loads(out)["result"] == dict(
                status="unverified", scope=None, reason=f"not proven: the run reached its limit of {why} raises it)"), (args, out)
            assert args[0] == MEMORY or took < int(args[1]) + 15, (args, took)
            reached |= names
            print("limit", *args, f"stopped the run after {took:.1f}s", flush=True)
        assert "lean" in reached, reached
        # One Lean process of this model needs gigabytes. The binary looks twice a second, so what counts is the memory that the
        # run holds for longer than that. Only a run whose Lean processes count can reach this limit.
        ring = "spock/specs/chang_roberts.spock", "three"
        code, out, _, _ = watched(*ROOM, of=ring)
        assert code == 0 and json.loads(out)["result"]["status"] == "verified-full", out
        held = max(min(size for at, size, _ in sizes if since <= at <= since + 1.2)
                   for since, *_ in sizes if since + 1.2 <= sizes[-1][0]) >> 20
        alone = max(size for *_, size in sizes) >> 20
        print(f"the run holds {held} MB for more than a second, and at most {alone} MB without the processes of check.py", flush=True)
        assert alone < 1024 < held, (alone, held)
        code, out, took, _ = watched(MEMORY, "1G", of=ring)
        assert code == 15 and json.loads(out)["result"]["reason"].startswith(
            f"not proven: the run reached its limit of 1024 MB of memory ({MEMORY}"), out
        print("limit", MEMORY, f"1G stopped the run after {took:.1f}s", flush=True)
        for end, code in [(signal.SIGINT, 130), (signal.SIGTERM, 143), (signal.SIGKILL, -signal.SIGKILL)]:
            ended = watched(end=end)
            assert ended[:2] == (code, b""), (end, ended)
            print(end.name, "left no process", flush=True)
        # The default is enough for a small model.
        assert self.run(LOST, "one_proc", "verified-full", room=())["engine"] == "induction"

    def steps(self) -> None:
        """A model that sets `step_properties` gets a claim that names them, or an omission that says so."""
        run = self.run
        assert run(SEATS, "first_booking_wins", "verified-full") == dict(
            status="verified-full", engine="induction", semantics="v1.1", step_properties=SEATS_KEPT)
        assert run(BARRIER, "six", "verified-full")["step_properties"] == dict(position=3, names=["barrier_property"])
        # Consent comes before any load, and a job that runs out of time still names its scope. This model has
        # so many starts that Lean needs a minute to load them.
        beans = self.graph(BEANS)
        asked = dict(graph=beans, model="thousand_beans", limit=1)
        job = self.home / "jobs/beans"
        job.mkdir(parents=True)
        check.stage(job, dict(asked, consent=False))
        self.rejected("an omission before the load", "Propose failed", check.compile_module, self.lean, self.lib, job,
                      "Propose", 20)
        assert (job / "refusal").read_text() == "projection consent required"
        (job / "consent").write_bytes(b"yes")
        (job / "scope.json").unlink()
        try:
            check.compile_module(self.lean, self.lib, job, "Propose", 5)
        except subprocess.TimeoutExpired:
            assert json.loads((job / "scope.json").read_text())["omitted"] == [["fairness", 5], ["properties", 6]]
            print("a load out of time names its scope", flush=True)
        else:
            raise AssertionError("thousand_beans loaded in five seconds")
        # The setting is no omission any more. The other one still needs consent.
        scope = dict(omitted=[["expect", 7]], constraints=[], pending=[])
        denied = run(SEATS, "booking_overwritten", "unverified")
        assert denied["reason"].startswith(CONSENT_REQUIRED) and denied["scope"] == scope
        assert run(SEATS, "booking_overwritten", "refuted", CONSENT) == dict(
            status="refuted", engine="finite", semantics="v1.1", scope=scope, step_properties=SEATS_KEPT,
            failure=STEP_SLOT, states=3)
        ship = run(IDIOMS, "ship_held_step", "refuted", CONSENT)
        assert (ship["failure"], ship["states"]) == (STEP_SLOT, 5) and ship["step_properties"]["names"] == ["s_pd"]
        false, fault = (lambda slot=0: {"stepPropertyFalse": {"slot": slot}}), {"stepPropertyFault": {"slot": 0}}
        for model, failure, states in [
                ("shared", false(), 3), ("falling", false(), 2), ("ordered", false(2), 3), ("false_first", false(), 3),
                # The engine's trace of a fault ends at the source, and Lean finds the target.
                ("faulting", fault, 3), ("fault_first", fault, 3),
                # The constraint excludes the target, and the step to it counts.
                ("outside", false(), 3), ("outside_step", false(), 3), ("wide_last", false(), 3),
                # A state that breaks an invariant comes first, and no step goes on from one.
                ("bad_state", SLOT, 3), ("bad_source", SLOT, 2)]:
            found = run(STEPS, model, "refuted")
            assert (found["failure"], found["states"]) == (failure, states), found
            assert found["scope"]["omitted"] == [] and found["step_properties"]["position"] == 3, found
        for model, status, names in [("climbs", "verified-full", ["rises"]), ("empty", "verified-full", []),
                                     ("still", "verified-full", ["moves", "faults_on_a_stutter"]),
                                     ("too_wide", "verified-full", ["wide"]),
                                     ("outside_holds", "verified-full-constrained", ["rises"])]:
            assert run(STEPS, model, status)["step_properties"] == dict(position=3, names=names)
        assert "step_properties" not in run(STEPS, "free", "verified-full")
        for model, why in [("bad_outside", "hidden: "), ("unanswered", "unsupported: constraint faults")]:
            assert run(STEPS, model, "unverified")["reason"].startswith(why)

        # Lean has no verdict on this property. Nothing hides that: the claim omits it, with consent only.
        lost = run(STEPS, "worded", "unverified")
        assert lost["reason"].startswith("unsupported step property: ") and lost["scope"]["omitted"] == []
        narrow = run(STEPS, "worded", "verified-projected", CONSENT)
        assert narrow["scope"]["omitted"] == [["step_properties", 3]] and "step_properties" not in narrow
        # Here the engine finds a step that breaks the omitted properties, so even that claim is withheld.
        assert run(STEPS, "worded_last", "unverified", CONSENT)["reason"] == "engine disagrees: it found a violation"
        # A set past the engine's own limit has no verdict on either side.
        lost = self.finite(dict(graph=self.graph(STEPS), model="too_many", consent=False, limit=2000))
        assert lost["reason"].startswith("unsupported step property: set budget"), lost

        # The engine reports a step that a spec does not have as a step property. Here it is none.
        for model, names in [("refined", ["turns"]), ("unrefined", ["turns"]), ("unlisted", [])]:
            assert (self.report(REFINING, model)["outcome"]["kind"] == "step_property") == (model != "refined")
            found = run(REFINING, model, "verified-full" if model == "refined" else "refuted")
            assert found["step_properties"] == dict(position=3, names=names), found
            assert model == "refined" or (found["failure"], found["states"]) == (failing("Step", 4), 4), found
        # Both fail on one step. The property comes first, and then nothing is said about the refinement.
        both = run(REFINING, "both", "refuted", CONSENT)
        assert (both["failure"], both["states"]) == (STEP_SLOT, 4), both
        assert both["scope"]["omitted"] == [["refines", 4]] and both["refinements"][0]["open"], both

    def step_traces(self) -> None:
        """The engine's trace of a failing step, and a certificate of one, are only proposals."""
        for source, model, omitted in [(IDIOMS, "ship_held_step", [["expect", 11]]), (STEPS, "faulting", [])]:
            graph, report = self.graph(source), self.report(source, model)
            # A search of one state finds nothing, so a verdict comes from the trace.
            ask = lambda engine: self.finite(dict(  # noqa: E731
                graph=graph, model=model, consent=True, limit=1, engine=engine))
            found = ask(report)
            assert found["status"] == "refuted" and found["scope"]["omitted"] == omitted, found
            assert bare(ask(dict(trace=report["trace"], outcome=dict(kind="ok")))) == bare(found)
            trace = report["trace"]
            if model == "ship_held_step":
                # Without its target it is like the trace of a fault, and Lean finds the same step.
                assert bare(ask(dict(report, trace=trace[:-1]))) == bare(found)
            for name, steps in [("cut", trace[:1]), ("skipped", trace[:1] + trace[2:]), ("headless", trace[1:]),
                                ("past the failure", [*trace, trace[0]]), ("empty", [])]:
                assert ask(dict(report, trace=steps))["reason"] == UNTRIED, (model, name)
                print("engine trace of a step,", name, "ignored", flush=True)

        def hinted(name: str, data: dict, model: str, status: str, *args: str) -> dict:
            path = self.home / f"step-{name}.json"
            path.write_text(json.dumps(data))
            return self.run(STEPS, model, status, HINT, str(path), *args)
        limit = ("--experimental-source-limit", "1")
        edge = json.loads((self.job("step-hint", STEPS, "shared")[0] / "edge.json").read_text())
        assert edge["step"] == ["false", 0] and len(edge["states"]) == 3, edge
        assert hinted("edge", edge, "shared", "refuted", *limit)["failure"] == STEP_SLOT
        states = edge["states"]
        for name, data in [("cut", dict(states=states[1:])), ("skipped", dict(states=[states[0], states[2]])),
                           ("headless", dict(states=states[:-1])), ("slot", dict(step=["false", 1])),
                           ("fault", dict(step=["fault", 0])), ("empty", dict(states=[]))]:
            assert hinted(name, dict(edge, **data), "shared", "unverified")["reason"] == "hint rejected: no proof", name
        for name, data, why in [("model", dict(model="climbs"), "another model"), ("shape", dict(step=["false"]), "step"),
                                ("policy", dict(policy="canonical-finite/1"), "certificate policy")]:
            reason = hinted(name, dict(edge, **data), "shared", "unverified")["reason"]
            assert reason.startswith("hint rejected: ") and why in reason, reason
        # Without the setting there is no property to fail.
        assert hinted("free", dict(edge, model="free"), "free", "unverified")["reason"] == "hint rejected: no proof"
        # A closure that holds every state, offered for a model whose steps fail. The table is the same.
        closed = json.loads((self.job("step-closure", STEPS, "climbs")[0] / "cert.json").read_text())
        assert hinted("closed", closed, "climbs", "verified-full", *limit)["step_properties"]["names"] == ["rises"]
        for model in ("shared", "faulting", "ordered"):
            assert hinted(f"closed-{model}", dict(closed, model=model), model,
                          "unverified")["reason"] == "hint rejected: no proof"

    def step_boundary(self) -> None:
        """Break the evidence of a failing step and of safe steps, and what the packet says of them."""
        prove = lambda job, inputs: check.prove(self.lean, self.lib, job, inputs)  # noqa: E731
        inspect = lambda job, inputs: check.inspect_job(self.lean, self.lib, job, inputs)  # noqa: E731

        def refused(name: str, job: Path, inputs: dict, why: str) -> None:
            self.rejected(name, "Audit failed", inspect, job, inputs)
            log = (job / "Audit.log").read_text()
            assert why in log.lower(), (name, log[:2000])
            # Lean goes on after an error, so a file may be there. The exit code decides, and nobody reads it.
            (job / "audited.json").unlink(missing_ok=True)

        # A kernel that sees every altered trace, without a proposal in the way.
        job, inputs = self.job("edge", SEATS, "booking_overwritten", engine=self.report(SEATS, "booking_overwritten"))
        assert json.loads((job / "plan.json").read_text())["route"] == "edge" and not (job / "cert.json").exists()
        prove(job, inputs)
        good = json.loads((job / "edge.json").read_text())
        states = good["states"]
        for name, edit in [("another slot", dict(step=["false", 1])), ("a fault", dict(step=["fault", 0])),
                           ("no last state", dict(states=states[1:])), ("no middle state", dict(states=[states[0], states[2]])),
                           ("no first state", dict(states=states[:-1])), ("a repeated state", dict(states=[states[0], *states]))]:
            (job / "edge.json").write_text(json.dumps(dict(good, **edit)))
            (job / "Verify.olean").unlink(missing_ok=True)
            self.rejected(f"failing step, {name}", "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
            assert "(kernel)" in (job / "Verify.log").read_text(), (job / "Verify.log").read_text()
        (job / "edge.json").write_text(json.dumps(good))
        check.compile_module(self.lean, self.lib, job, "Verify")

        packet = json.loads((job / "packet.json").read_text())
        assert packet["steps"] == SEATS_KEPT and packet["strategy"] == "replay", packet
        write = lambda job, data: (job / "packet.json").write_text(  # noqa: E731
            json.dumps(data, separators=(",", ":"), ensure_ascii=False))
        omitted = dict(packet["scope"], omitted=[["step_properties", 5], ["expect", 7]])
        for name, edit, why in [
                ("a failing step without its property", dict(steps=None), "stepviolation"),
                ("a failing step and an omission", dict(steps=None, scope=omitted), "stepviolation"),
                ("another property", dict(steps=dict(SEATS_KEPT, names=["bookings_lost"])), "evidence drift"),
                ("another position", dict(steps=dict(SEATS_KEPT, position=6)), "evidence drift"),
                ("covered and omitted", dict(scope=omitted), "evidence drift"),
                ("another failure", dict(failure=SLOT), "evidence drift"), ("no failure", dict(failure=None), "evidence drift"),
                ("another length", dict(states=4), "evidence drift")]:
            write(job, dict(packet, **edit))
            refused(name, job, inputs, why)
        write(job, packet)
        shutil.copyfile(job / "edge.json", job / "cert.json")
        refused("two certificates", job, inputs, "two certificates")
        (job / "cert.json").unlink()
        assert inspect(job, inputs)["failure"] == STEP_SLOT

        # Safe states and safe steps. The theorem is about both, and no packet turns it into one about less.
        safe, inputs = self.job("steady", SEATS, "first_booking_wins")
        prove(safe, inputs)
        kept = json.loads((safe / "packet.json").read_text())
        wide = json.loads((safe / "scope.json").read_text())
        less = dict(wide, omitted=[["step_properties", 5]])
        write(safe, dict(kept, steps=None))
        refused("the older claim of a proof with steps", safe, inputs, "mismatch")
        write(safe, kept)
        assert inspect(safe, inputs)["step_properties"] == SEATS_KEPT
        (safe / "audited.json").unlink()
        # The proof and the evidence of the failing model do not make this one fail.
        self.lend(job, safe)
        (safe / "cert.json").rename(safe / "kept.json")
        shutil.copyfile(job / "edge.json", safe / "edge.json")
        write(safe, dict(kept, failure=STEP_SLOT, states=3))
        refused("the failing step of another model", safe, inputs, "mismatch")

        # A proof about the states alone is honest if it says so, and then it needs consent.
        states_only, inputs = self.job("states-only", SEATS, "first_booking_wins")
        plan = json.loads((states_only / "plan.json").read_text())
        (states_only / "plan.json").write_text(json.dumps(dict(plan, steps=False)))
        alone = dict(kept, steps=None, scope=less)
        write(states_only, alone)
        (states_only / "scope.json").write_text(json.dumps(less))
        prove(states_only, inputs)
        refused("safe states under the statement of safe steps", states_only, inputs, "evidence drift")
        write(states_only, dict(alone, receipt=dict(kept["receipt"], statement="SourceStatementV11.Claim")))
        said = inspect(states_only, inputs)
        assert said["status"] == "verified-projected" and said["scope"]["omitted"] == [["step_properties", 5]], said
        assert "step_properties" not in said
        (states_only / "audited.json").unlink()
        denied = dict(inputs, consent=b"no")
        (states_only / "consent").write_bytes(b"no")
        self.rejected("an omission without consent", "projection consent required", inspect, states_only, denied)
        (states_only / "consent").write_bytes(b"yes")
        (states_only / "audited.json").unlink(missing_ok=True)
        write(states_only, kept)
        refused("safe states published as safe steps", states_only, inputs, "mismatch")
        pending = "(SourceStatementV11.pendingOf Job.subject Job.model)"
        for name, setting in [("none", "none"), ("other", '(some ⟨5, ["bookings_lost"]⟩)'), ("empty", "(some ⟨5, []⟩)")]:
            text = f"StepStatementV11.Claim Job.subject Job.model .Full [] {setting} {pending} .safe"
            proved = self.home / "jobs/steady"
            if name == "none":
                shutil.copyfile(proved / "kept.json", proved / "cert.json")
                (proved / "edge.json").unlink()
                (proved / "Verify.olean").unlink()
                check.compile_module(self.lean, self.lib, proved, "Verify")
            (proved / "Forged.lean").write_text(f"import Verify\nexample : {text} := Job.verified\n")
            self.rejected(f"a claim of steps, {name}", "Forged failed", check.compile_module, self.lean, self.lib, proved, "Forged")
            assert "mismatch" in (proved / "Forged.log").read_text().lower()

    def maps(self) -> None:
        """Every request of `refines` has an occurrence, a standing, and an outcome or an omission."""
        run = self.run
        entry = lambda position, index, spec, name: dict(  # noqa: E731
            position=position, index=index, spec=[spec], map=["State", name], standing="selected", open=False)
        specs = "spock/specs"
        # The proposer goes first and can prove this request by induction, from invariants that it found itself. The
        # finite route still has to replay it, with the same request decided.
        locked = [entry(3, 0, f"{specs}/lock.spock#main", "as_lock")]
        proved = run(PETERSON, "two_procs", "verified-full", keep_receipt=True)
        receipt = proved.pop("receipt")
        assert (receipt["statement"], receipt["invariants"]) == ("RefineStatementV11.Claim", "proposed"), receipt
        assert proved == dict(status="verified-full", engine="induction", semantics="v1.1", refinements=locked), proved
        replayed = self.finite(self.sent(PETERSON, "two_procs"))
        assert (replayed["status"], replayed["engine"], replayed["refinements"]) == ("verified-full", "finite", locked), \
            replayed
        assert run(LOCKED, "two_threads", "verified-full")["refinements"] == [
            entry(2, 0, f"{specs}/increment_abstract.spock#main", "as_abstract"),
            entry(2, 1, f"{specs}/increment_racy.spock#main", "as_racy")]
        # The lost update: both threads read 0, and then both write 1. Every state is safe.
        racy = run(RACY, "two_threads", "refuted")
        assert racy == dict(status="refuted", engine="finite", semantics="v1.1", failure=failing("Step", 2), states=5,
                            scope=dict(omitted=[], constraints=[], pending=[]),
                            refinements=[entry(2, 0, f"{specs}/increment_abstract.spock#main", "as_abstract")])
        states = [s["state"] for s in self.report(RACY, "two_threads")["trace"]]
        assert [s["counter"] for s in states] == [0, 0, 0, 1, 1], states

        holds, fails, left = "selected", "selected", "selected open"
        fair, unread = "fair open", "unsupported open"
        step, start = (lambda k=0: failing("Step", 3, k)), (lambda k=0: failing("Start", 3, k))
        full, held, less = "verified-full", "verified-full-constrained", "verified-projected"
        for model, status, failure, length, requests in [
                ("capped", full, None, 0, [holds]), ("stutters", full, None, 0, [holds]),
                ("ranged", full, None, 0, [holds]), ("no_fairness", full, None, 0, [holds]),
                ("renamed", full, None, 0, [holds, holds]),
                # Equal requests are two. Each has an occurrence, and a failure names the first.
                ("twice", full, None, 0, [holds, holds]),
                ("twice_illegal", "refuted", step(), 5, [fails, left]),
                ("first", "refuted", step(), 5, [fails, left]), ("second", "refuted", step(1), 5, [left, fails]),
                # Nothing makes the model of a fair request go on, so it fails at once. An illegal step of its sibling comes
                # first, and the proof judges the sibling of one that Lean cannot read.
                ("one_fair", "refuted", {"fairnessFalse": dict(position=3, index=1, clause=0)}, 1, [left, "fair"]),
                ("one_fair_illegal", "refuted", step(1), 5, [fair, fails]),
                ("unsupported", less, None, 0, [unread, holds]), ("too_wide", full, None, 0, [holds]),
                # A constraint excludes the start or the target, and the request is about them anyway.
                ("bad_start", "refuted", start(), 1, [fails]), ("excluded_start", "refuted", start(), 1, [fails]),
                ("excluded_step", "refuted", step(), 5, [fails]), ("excluded_step_by_step", "refuted", step(), 5, [fails]),
                ("early_outside", held, None, 0, [holds]),
                # The state is known when the illegal step to it is found.
                ("shared", "refuted", step(), 3, [fails]),
                # A state and a step property come first.
                ("invariant_first", "refuted", SLOT, 5, [left]), ("property_first", "refuted", STEP_SLOT, 5, [left]),
                ("early_state", "refuted", SLOT, 3, [left]), ("early_property", "refuted", STEP_SLOT, 3, [left]),
                ("property_holds", "refuted", step(), 5, [fails])]:
            open_ = [i for i, said in enumerate(requests) if said.endswith(" open")]
            if open_:
                denied = run(MAPS, model, "unverified")
                assert denied["reason"].startswith(CONSENT_REQUIRED), denied
                assert ["refines", 3] in denied["scope"]["omitted"] and denied["scope"]["pending"], denied
            found = run(MAPS, model, status, *([CONSENT] if open_ else []))
            said = [("unsupported" if isinstance(e["standing"], dict) else e["standing"]) + " open" * e["open"]
                    for e in found["refinements"]]
            assert said == requests and [e["index"] for e in found["refinements"]] == list(range(len(said))), found
            scope = found.get("scope", dict(omitted=[], pending=[]))
            assert (["refines", 3] in scope["omitted"]) == bool(open_) and len(scope["pending"]) == len(open_), found
            assert (found.get("failure"), found.get("states", 0)) == (failure, length), found
        # Without a value of a map or of a spec there is no verdict, not even one that leaves the request open.
        for model, why in [("undefined", "a map or a spec faults"), ("undefined_outside", "a map or a spec faults"),
                           ("undefined_second", "a map or a spec faults"), ("faulting_branch", "a map or a spec faults"),
                           ("faulting_outside", "a map or a spec faults"), ("faulting_start", "a map or a spec faults")]:
            lost = run(MAPS, model, "unverified", CONSENT)
            assert lost["reason"].startswith(f"unsupported refinement: {why}") and lost["scope"]["pending"], lost
        # A spec with a set past the engine's own limit is no fault. The finite route has no verdict.
        lost = self.finite(dict(graph=self.graph(MAPS), model="too_many", consent=True, limit=2000))
        assert lost["reason"] == "unsupported refinement: set budget" and lost["scope"]["pending"], lost
        for model, why in [("unanswered", "unsupported: constraint faults"), ("excluded_start_bad", "hidden: ")]:
            assert run(MAPS, model, "unverified", CONSENT)["reason"].startswith(why)
        assert "refinements" not in run(MAPS, "none", "verified-full")

    def variant(self, folder: str, extra: str = "", *edits: tuple[str, str], source: str = "low") -> str:
        """The controls of the refinement maps in a folder of their own, with some text changed or added."""
        place = self.home / folder
        place.mkdir()
        for path in (ROOT / MAPS).parent.glob("*.spock"):
            text = path.read_text()
            if path.stem == source:
                for old, new in edits:
                    assert text.count(old) == 1, old
                    text = text.replace(old, new)
            (place / path.name).write_text(text + (extra if path.stem == "low" else ""))
        return f"{folder}/low.spock"

    def map_sources(self) -> None:
        """A changed map, spec or owner changes the outcome, or there is none."""
        run, home = self.run, self.home

        def changed(folder: str, source: str, *edits: tuple[str, str], entry: str) -> str:
            place = home / folder / "spock/specs"
            place.mkdir(parents=True)
            for path in (ROOT / "spock/specs").glob("*.spock"):
                shutil.copyfile(path, place / path.name)
            text = (place / source).read_text()
            for old, new in edits:
                assert text.count(old) == 1, old
                text = text.replace(old, new)
            (place / source).write_text(text)
            return f"spock/specs/{entry}"

        for name, source, edits, entry, model, failure in [
                ("map-body", "peterson.spock", [("A4 => L2,", "A4 => L0,")], "peterson.spock", "two_procs", failing("Step", 3)),
                ("spec-step", "increment_abstract.spock", [("counter: self.counter + 1", "counter: self.counter + 2")],
                 "increment_locked.spock", "two_threads", failing("Step", 2)),
                ("spec-start", "lock.spock", [("pc: { p -> L0 for p: Proc }, lock: 1", "pc: { p -> L0 for p: Proc }, lock: 0")],
                 "peterson.spock", "two_procs", failing("Start", 3)),
                ("second-map", "increment_locked.spock", [("Done => increment_racy::Pc::Done", "Done => increment_racy::Pc::Start")],
                 "increment_locked.spock", "two_threads", failing("Step", 2, 1))]:
            path = changed(name, source, *edits, entry=entry)
            assert run(path, model, "refuted", CONSENT, cwd=home / name)["failure"] == failure
        # The two maps, or the two specs, change places. The engine refuses that, and so does Lean behind it.
        abstract, racy = "increment_abstract::main via State::as_abstract", "increment_racy::main via State::as_racy"
        for name, edits in [("swapped-maps", [(abstract, "increment_abstract::main via State::as_racy"),
                                              (racy, "increment_racy::main via State::as_abstract")]),
                            ("swapped-specs", [(abstract, racy.replace("State::as_racy", "State::as_abstract")),
                                               (racy, abstract.replace("State::as_abstract", "State::as_racy"))])]:
            text = (ROOT / LOCKED).read_text()
            for i, (old, _) in enumerate(edits):
                assert text.count(old) == 1, old
                text = text.replace(old, f"@{i}")
            path = changed(name, "increment_locked.spock", entry="increment_locked.spock")
            for i, (_, new) in enumerate(edits):
                text = text.replace(f"@{i}", new)
            (home / name / path).write_text(text)
            assert run(path, "two_threads", "unverified", CONSENT, cwd=home / name)["reason"].startswith("engine refused: ")
            behind = self.finite(dict(graph=self.graph(path, home / name), model="two_threads", consent=True, limit=2000))
            assert behind["reason"].startswith("unsupported source: ") and "map signature" in behind["reason"], behind

        # Lean has no verdict on the step property, and a request is about the same steps. The claim leaves both out.
        wide = ("    fn capped(self) -> high::State {",
                "    fn wide(self, next: State) -> Bool { tried(self.x) == Some(true) }\n"
                "    fn capped(self) -> high::State {")
        path = self.variant("maps-wide", """
model wide { ..capped; step_properties = [State::wide]; }
model wide_illegal { ..illegal; step_properties = [State::wide]; }
model huge_illegal { ..capped; refines = [high::worded via State::same, high::count via State::capped]; }

fn seen(x: Int) -> Option<Int> { Some(x) }
fn tried(x: Int) -> Option<Bool> { if seen(x)? == x { Some(true) } else { None } }
""", wide)
        assert run(path, "wide", "unverified", cwd=home)["reason"].startswith("unsupported step property: ")
        narrow = run(path, "wide", "verified-projected", CONSENT, cwd=home)
        assert [name for name, _ in narrow["scope"]["omitted"]] == ["refines", "step_properties"], narrow
        assert len(narrow["scope"]["pending"]) == 1 and not {"refinements", "step_properties"} & set(narrow), narrow
        # The engine finds that the request fails, so the claim that leaves it out is withheld too.
        assert run(path, "wide_illegal", "unverified", CONSENT, cwd=home)["reason"] == "engine disagrees: it found a violation"
        # Here Lean names the request that it cannot read, with the reason. The engine is asked about the other.
        assert self.engine_outcome(path, "huge_illegal")["kind"] == "step_property"
        other = run(path, "huge_illegal", "verified-projected", CONSENT, cwd=home)
        assert [e["open"] for e in other["refinements"]] == [True, False], other

    def engine_outcome(self, source: str, model: str) -> dict:
        proc = subprocess.run([self.binary, "check", source, "--model", model, "--json", "--no-cache"],
                              cwd=self.home, stdout=subprocess.PIPE, timeout=60)
        return json.loads(proc.stdout)["outcome"]

    def map_traces(self) -> None:
        """The engine's trace to a request that fails, and a certificate of one, are only proposals."""
        for source, model, failure in [(RACY, "two_threads", failing("Step", 2)), (MAPS, "second", failing("Step", 3, 1)),
                                       (MAPS, "excluded_step", failing("Step", 3)), (MAPS, "excluded_start", failing("Start", 3))]:
            graph, report = self.graph(source), self.report(source, model)
            # A search of one state finds nothing past the starts, so a verdict comes from the trace.
            ask = lambda engine: self.finite(dict(  # noqa: E731
                graph=graph, model=model, consent=True, limit=1, engine=engine))
            found, trace = ask(report), report["trace"]
            assert (found["failure"], found["states"]) == (failure, len(trace)), found
            assert bare(ask(dict(trace=trace, outcome=dict(kind="ok")))) == bare(found)
            if len(trace) > 1:
                for name, steps in [("cut", trace[:-1]), ("skipped", trace[:1] + trace[2:]), ("headless", trace[1:]),
                                    ("past the failure", [*trace, trace[0]]), ("empty", [])]:
                    assert ask(dict(report, trace=steps))["reason"] == UNTRIED, (model, name)
                    print("engine trace of a request,", name, "ignored", flush=True)

        def hinted(name: str, data: dict, model: str, status: str, *args: str) -> dict:
            path = self.home / f"map-{name}.json"
            path.write_text(json.dumps(data))
            return self.run(MAPS, model, status, HINT, str(path), CONSENT, *args)
        limit = ("--experimental-source-limit", "1")
        good = json.loads((self.job("map-hint", MAPS, "second")[0] / "map.json").read_text())
        assert good["refinement"] == ["step", 3, 1] and len(good["states"]) == 5, good
        assert hinted("good", good, "second", "refuted", *limit)["failure"] == failing("Step", 3, 1)
        states = good["states"]
        for name, data in [("cut", dict(states=states[1:])), ("skipped", dict(states=[states[0], *states[2:]])),
                           ("headless", dict(states=states[:-1])), ("empty", dict(states=[])),
                           ("sibling", dict(refinement=["step", 3, 0])), ("index", dict(refinement=["step", 3, 2])),
                           ("position", dict(refinement=["step", 2, 1])), ("start", dict(refinement=["start", 3, 1]))]:
            assert hinted(name, dict(good, **data), "second", "unverified")["reason"] == "hint rejected: no proof", name
        for name, data, why in [("model", dict(model="first"), "another model"),
                                ("shape", dict(refinement=["step", 3]), "refinement failure"),
                                ("negative", dict(refinement=["step", 3, -1]), "refinement failure"),
                                ("policy", dict(policy="canonical-finite/1"), "certificate policy")]:
            reason = hinted(name, dict(good, **data), "second", "unverified")["reason"]
            assert reason.startswith("hint rejected: ") and why in reason, reason
        # Equal requests fail together, and the failure is that of the first.
        same = json.loads((self.job("map-equal", MAPS, "twice_illegal")[0] / "map.json").read_text())
        assert hinted("twice", same, "twice_illegal", "refuted", *limit)["failure"] == failing("Step", 3)
        assert hinted("twice-second", dict(same, refinement=["step", 3, 1]), "twice_illegal",
                      "unverified")["reason"] == "hint rejected: no proof"
        # A model without requests, and one whose requests hold, have none that fails.
        for model in ("none", "capped"):
            assert hinted(f"in-{model}", dict(good, model=model), model, "unverified")["reason"] == "hint rejected: no proof"
        # A closure that holds every state, offered for models with the same states in which a request fails.
        closed = json.loads((self.job("map-closure", MAPS, "capped")[0] / "cert.json").read_text())
        assert hinted("closed", closed, "capped", "verified-full", *limit)["refinements"][0]["open"] is False
        for model in ("illegal", "second", "twice_illegal", "undefined", "faulting_branch", "faulting_start", "bad_start"):
            assert hinted(f"closed-{model}", dict(closed, model=model), model,
                          "unverified")["reason"] == "hint rejected: no proof"

    def map_boundary(self) -> None:
        """Break the evidence about requests of `refines`, and what the packet says of them."""
        prove = lambda job, inputs: check.prove(self.lean, self.lib, job, inputs)  # noqa: E731
        inspect = lambda job, inputs: check.inspect_job(self.lean, self.lib, job, inputs)  # noqa: E731

        def refused(name: str, job: Path, inputs: dict, why: str) -> None:
            self.rejected(name, "Audit failed", inspect, job, inputs)
            log = (job / "Audit.log").read_text()
            assert why in log.lower(), (name, log[:2000])
            (job / "audited.json").unlink(missing_ok=True)

        def write(job: Path, data: dict) -> None:
            (job / "packet.json").write_text(json.dumps(data, separators=(",", ":"), ensure_ascii=False))

        def packet(job: Path) -> dict:
            return json.loads((job / "packet.json").read_text())

        def gated(job: Path) -> None:
            """The shared audit counts what the CLI's does."""
            module, gate = GATES["v1.1"]
            (job / "Gate.lean").write_text(f"import Verify\nimport {module}\n{gate}\n")
            check.compile_module(self.lean, self.lib, job, "Gate")
            count = r"Job.verified: \d+ constants .*"
            log = (job / "Audit.log").read_text()
            assert log.count("(0 banned)") == 2 and re.findall(count, (job / "Gate.log").read_text()) == re.findall(count, log)

        # The second of two requests fails. The kernel sees every altered trace, without a proposal in the way.
        job, inputs = self.job("map-edge", MAPS, "second", engine=self.report(MAPS, "second"))
        assert json.loads((job / "plan.json").read_text())["route"] == "map" and not (job / "cert.json").exists()
        prove(job, inputs)
        good = json.loads((job / "map.json").read_text())
        states = good["states"]
        for name, edit in [("the request that holds", dict(refinement=["step", 3, 0])), ("no such request", dict(refinement=["step", 3, 2])),
                           ("another setting", dict(refinement=["step", 4, 1])), ("a start", dict(refinement=["start", 3, 1])),
                           ("no last state", dict(states=states[1:])), ("no middle state", dict(states=[states[0], *states[2:]])),
                           ("no first state", dict(states=states[:-1])), ("a repeated state", dict(states=[states[0], *states]))]:
            (job / "map.json").write_text(json.dumps(dict(good, **edit)))
            (job / "Verify.olean").unlink(missing_ok=True)
            self.rejected(f"failing request, {name}", "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
            assert "(kernel)" in (job / "Verify.log").read_text(), (job / "Verify.log").read_text()
        (job / "map.json").write_text(json.dumps(good))
        check.compile_module(self.lean, self.lib, job, "Verify")
        said = packet(job)
        held, failed = said["refinements"]
        closed = dict(said["scope"], omitted=[], pending=[])
        for name, edit in [
                ("no requests", dict(refinements=None)), ("a missing request", dict(refinements=[failed])),
                ("a repeated request", dict(refinements=[held, failed, failed])), ("other order", dict(refinements=[failed, held])),
                ("an open request called closed", dict(refinements=[dict(held, open=False), failed])),
                ("a scope without the open request", dict(scope=closed)),
                ("both", dict(scope=closed, refinements=[dict(held, open=False), failed])),
                ("another occurrence", dict(refinements=[held, dict(failed, index=2)])),
                ("another map", dict(refinements=[held, dict(failed, map=["State", "capped"])])),
                ("another failure", dict(failure=failing("Step", 3))), ("a failing step", dict(failure=STEP_SLOT)),
                ("no failure", dict(failure=None)), ("another length", dict(states=4))]:
            write(job, dict(said, **edit))
            refused(f"failing request, {name}", job, inputs, "evidence drift")
        write(job, said)
        shutil.copyfile(job / "map.json", job / "edge.json")
        refused("two certificates of failures", job, inputs, "two certificates")
        (job / "edge.json").unlink()
        assert inspect(job, inputs)["failure"] == failing("Step", 3, 1)
        gated(job)

        # One request holds and the other is fair. No packet and no statement calls that Full.
        fair, inputs = self.job("map-fair", MAPS, "one_fair")
        prove(fair, inputs)
        said = packet(fair)
        kept, left = said["refinements"]
        closed = dict(said["scope"], omitted=[], pending=[])
        for name, edit in [("called selected", dict(refinements=[kept, dict(left, standing="selected")])),
                           ("called closed", dict(refinements=[kept, dict(left, open=False)])),
                           ("not pending", dict(scope=dict(said["scope"], pending=[]))), ("no omission", dict(scope=closed)),
                           ("nowhere", dict(scope=closed, refinements=[kept]))]:
            write(fair, dict(said, **edit))
            scope = (fair / "scope.json").read_text()
            (fair / "scope.json").write_text(json.dumps(dict(said, **edit)["scope"]))
            refused(f"fair request, {name}", fair, inputs, "evidence drift")
            (fair / "scope.json").write_text(scope)
        write(fair, said)
        assert inspect(fair, inputs)["status"] == "verified-projected"
        (fair / "audited.json").unlink()
        denied = dict(inputs, consent=b"no")
        (fair / "consent").write_bytes(b"no")
        self.rejected("a fair request without consent", "projection consent required", inspect, fair, denied)
        (fair / "consent").write_bytes(b"yes")
        (fair / "audited.json").unlink(missing_ok=True)
        whole = '(.Projected ("refines", 3) [])'
        entry = lambda *said: "[" + ", ".join(f"(⟨3, {i}⟩, .{s})" for i, s in said) + "]"  # noqa: E731
        open_ = "(RefineStatementV11.pendingOf Job.subject Job.model .finite .safe)"
        for name, route, scope, requests, pending in [
                ("true", "finite", whole, entry((0, "selected"), (1, "fair")), open_),
                ("full", "finite", ".Full", entry((0, "selected"), (1, "fair")), open_),
                ("both-selected", "finite", whole, entry((0, "selected"), (1, "selected")), open_),
                ("missing", "finite", whole, entry((0, "selected")), open_),
                ("twice", "finite", whole, entry((0, "selected"), (0, "selected"), (1, "fair")), open_),
                ("reordered", "finite", whole, entry((1, "fair"), (0, "selected")), open_),
                ("none-open", "finite", whole, entry((0, "selected"), (1, "fair")), "[]"),
                ("other-route", "states", whole, entry((0, "unasked"), (1, "unasked")),
                 "(RefineStatementV11.pendingOf Job.subject Job.model .states .safe)")]:
            text = f"RefineStatementV11.Claim Job.subject Job.model .{route} {scope} [] none {requests} {pending} .safe"
            (fair / "Forged.lean").write_text(f"import Verify\nexample : {text} := Job.verified\n")
            if name == "true":
                check.compile_module(self.lean, self.lib, fair, "Forged")
                continue
            self.rejected(f"a claim of requests, {name}", "Forged failed", check.compile_module, self.lean, self.lib, fair, "Forged")
            assert "mismatch" in (fair / "Forged.log").read_text().lower()

        # A proof about the states and the steps alone is no proof about the requests, and the packet cannot
        # choose the older claim: the source has requests, and the proof lists states.
        less, inputs = self.job("map-less", MAPS, "capped")
        said = packet(less)
        plan = json.loads((less / "plan.json").read_text())
        (less / "plan.json").write_text(json.dumps(dict(plan, maps=False, steps=False)))
        entry = said["refinements"][0]
        scope = dict(said["scope"], omitted=[["refines", 3]], pending=[[3, [entry["spec"], entry["map"]]]])
        write(less, dict(said, refinements=None, scope=scope))
        (less / "scope.json").write_text(json.dumps(scope))
        try:
            prove(less, inputs)
        except check.Refusal as error:
            assert str(error) == "Verify failed", error
            print("an older claim of a model with requests rejected:", error, flush=True)
        else:
            refused("an older claim of a model with requests", less, inputs, "mismatch")

        # Theorems and evidence of one model do not serve another. All of these have the same states.
        jobs = {}
        for name in ("renamed", "twice", "capped"):
            jobs[name] = self.job(f"map-{name}", MAPS, name)
            prove(*jobs[name])
            assert inspect(*jobs[name])["status"] == "verified-full"
            (jobs[name][0] / "audited.json").unlink()
        gated(jobs["renamed"][0])
        for name, donor in [("renamed", "twice"), ("twice", "capped"), ("capped", "renamed")]:
            target, inputs = self.job(f"map-{donor}-for-{name}", MAPS, name)
            self.lend(jobs[donor][0], target)
            refused(f"the proof of {donor} for {name}", target, inputs, "mismatch")

    def map_slices(self) -> None:
        """The requests are judged in the pieces of the closure. None may be left out."""
        job, inputs = self.job("map-slices", PETERSON, "two_procs")
        plan = json.loads((job / "plan.json").read_text())
        assert plan["route"] == "slots" and plan["maps"] and plan["states"] == 42, plan
        (job / "plan.json").write_text(json.dumps(dict(plan, depth=2)))
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        # The checked request list must agree with both the model and the final claim.
        self.recompiled("requests missing from the source check", job, "Bound", "standings%", "[]", "(kernel)")
        self.recompiled("requests missing from the claim", job, "Verify", "standings%", "[]", "mismatch")
        # Each child must cover its own subtree with all three premises.
        join = "Covered.node c_00 s_0 c_01"
        self.recompiled("closure alone", job, "Verify", join, "Covered.node c_00 s_0 c_01.1", "mismatch")
        self.recompiled("repeated refinement slice", job, "Verify", join, "Covered.node c_00 s_0 c_00", "mismatch")
        # Even two valid slots for the right targets cannot trade places.
        slots = job / "slots_01.json"
        original = slots.read_bytes()
        hints = json.loads(original)
        row = next(row for row in hints["slots"] if len(row) >= 2 and row[0] != row[1])
        (job / "Part01.olean").unlink()
        for name, changed in [("reordered raw successors", [row[1], row[0], *row[2:]]),
                              ("missing raw successor", row[:-1])]:
            row[:] = changed
            slots.write_text(json.dumps(hints))
            self.rejected(name, "Part01 failed", check.compile_module, self.lean, self.lib, job, "Part01")
            assert "(kernel)" in (job / "Part01.log").read_text()
            assert not (job / "Part01.olean").exists()
        slots.write_bytes(original)
        check.compile_module(self.lean, self.lib, job, "Part01")
        # The starts are a check of their own.
        verify = (job / "Verify.lean").read_text()
        assert verify.count(check.OPENS) == 1
        (job / "Verify.lean").write_text(verify.replace(check.OPENS, ""))
        self.rejected("a closure without its starts", "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
        assert "opens" in (job / "Verify.log").read_text()

        # A search tree in parts.
        job, inputs = self.job("map-parts", LOCKED, "two_threads")
        plan = json.loads((job / "plan.json").read_text())
        assert plan["route"] == "whole" and plan["states"] == 9, plan
        (job / "plan.json").write_text(json.dumps(dict(plan, ms=2 * check.PART_SECONDS / check.KERNEL_RATE)))
        check.prove(self.lean, self.lib, job, inputs)
        assert len(list(job.glob("Part*.olean"))) == 2
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        # Keep the start, but remove a state it can reach in the first subtree.
        missing = job.with_name("map-missing-state")
        shutil.copytree(job, missing, ignore=shutil.ignore_patterns("*.olean", "*.log", "audited.json"))
        cert = json.loads((missing / "cert.json").read_bytes())
        cert["states"].pop(1)
        (missing / "cert.json").write_text(json.dumps(cert))
        check.compile_module(self.lean, self.lib, missing, "Subject")
        self.rejected("tree missing a successor", "Part0 failed", check.compile_module, self.lean, self.lib, missing, "Part0")
        assert "(kernel)" in (missing / "Part0.log").read_text()
        assert not (missing / "Part0.olean").exists()
        part = (job / "Part1.lean").read_text()
        cut = re.sub(r"theorem m1 .*\n", "", part)
        assert cut != part
        (job / "Part1.lean").write_text(cut)
        for module in ("Part1", "Verify"):
            (job / f"{module}.olean").unlink()
        check.compile_module(self.lean, self.lib, job, "Part1")
        self.rejected("a part without its requests", "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
        assert "m1" in (job / "Verify.log").read_text()

        # By slot within a constraint, which excludes the step from 70 to 71. The requests judge it anyway.
        step = "if self.credit < 90 { self.credit + 1 } else { 7 }"
        text = COUNTER.format(step=step, bound="self.credit <= 71")
        text = text.replace("<= 8", "<= 70").replace("    fn low", """    fn same(self) -> State { self }
    action climb(self) -> State { require self.credit < {top}; Self { ..self, credit: self.credit + 1 } }
    fn low""").replace("model counter", "spec climbing { init = State::init; next = State::climb; }\nmodel counter")
        text = text.replace("deadlock = false;", "constraints = [State::low]; refines = [climbing via State::same];"
                            " deadlock = false;")
        for name, top in (("climbing", "80"), ("barred", "70")):
            (self.home / f"{name}.spock").write_text(text.replace("{top}", top))
        job, _ = self.job("held-maps", "climbing.spock", "counter", self.home)
        assert json.loads((job / "plan.json").read_text())["route"] == "slotsC"
        held = self.run("climbing.spock", "counter", "verified-full-constrained", cwd=self.home)
        assert held["scope"] == dict(omitted=[], constraints=[["constraints", 3]], pending=[]), held
        assert [e["open"] for e in held["refinements"]] == [False], held
        barred = self.run("barred.spock", "counter", "refuted", cwd=self.home)
        assert (barred["failure"], barred["states"]) == (failing("Step", 4), 65), barred

        # A slot-zero target is still a raw step. Try the same table against a
        # property or a refinement broken only by that last, excluded transition.
        both = text.replace("    fn same", "    fn rises(self, next: State) -> Bool { next.credit <= 71 }\n    fn same")
        both = both.replace("refines =", "step_properties = [State::rises]; refines =").replace("{top}", "80")
        self.place("both.spock", both)
        valid, inputs = self.job("joint", "both.spock", "counter", self.home)
        plan = json.loads((valid / "plan.json").read_text())
        assert plan["route"] == "slotsC" and plan["listedSteps"] and plan["maps"], plan
        (valid / "plan.json").write_text(json.dumps(dict(plan, depth=2)))
        check.prove(self.lean, self.lib, valid, inputs)
        assert check.inspect_job(self.lean, self.lib, valid, inputs)["status"] == "verified-full-constrained"
        for name, bad in [("property", both.replace("next.credit <= 71", "next.credit <= 70")),
                          ("refinement", both.replace("credit < 80", "credit < 70"))]:
            self.place(f"{name}.spock", bad)
            changed, inputs = self.job(f"joint-{name}", f"{name}.spock", "counter", self.home, propose=False)
            for file in ("cert.json", "plan.json"):
                shutil.copyfile(valid / file, changed / file)
            self.rejected(f"excluded target breaks {name}", "Part11 failed", check.prove,
                          self.lean, self.lib, changed, inputs)
            assert "(kernel)" in (changed / "Part11.log").read_text()

        # Without constraints, 71 is in the table. Every target has a valid
        # slot and image, but the spec can still forbid the step from 70 to 71.
        plain = text.replace("constraints = [State::low]; ", "")
        plain = plain.replace(step, "if self.credit < 71 { self.credit + 1 } else { self.credit }")
        self.place("plain.spock", plain.replace("{top}", "80"))
        valid, inputs = self.job("plain-map", "plain.spock", "counter", self.home)
        plan = json.loads((valid / "plan.json").read_text())
        assert plan["route"] == "slots" and plan["maps"] and plan["states"] == 65, plan
        (valid / "plan.json").write_text(json.dumps(dict(plan, depth=2)))
        check.prove(self.lean, self.lib, valid, inputs)
        assert check.inspect_job(self.lean, self.lib, valid, inputs)["status"] == "verified-full"
        self.place("blocked.spock", plain.replace("{top}", "70"))
        blocked, inputs = self.job("blocked-map", "blocked.spock", "counter", self.home, propose=False)
        for file in ("cert.json", "plan.json"):
            shutil.copyfile(valid / file, blocked / file)
        self.rejected("covered target breaks refinement", "Part11 failed", check.prove,
                      self.lean, self.lib, blocked, inputs)
        assert "(kernel)" in (blocked / "Part11.log").read_text()

        # Each source has eight distinct targets, twice each. Even the
        # last target must meet the property, and every duplicate needs a slot.
        wide = """
struct State { credit: Int }
impl State {
    action init() -> State { State { credit: 0 } }
    action next(self) -> State {
        any i in 0..16 { State { credit: (self.credit + (i % 8)) % 33 } }
    }
    fn same(self) -> State { self }
    fn fits(self, other: State) -> Bool { other.credit < 33 }
}
spec moves { init = State::init; next = State::next; }
model counter {
    init = State::init;
    next = State::next;
    step_properties = [State::fits];
    refines = [moves via State::same];
}
"""
        self.place("targets.spock", wide)
        valid, inputs = self.job("targets", "targets.spock", "counter", self.home)
        plan = json.loads((valid / "plan.json").read_text())
        assert plan["route"] == "slots" and plan["listedSteps"] and plan["maps"], plan
        (valid / "plan.json").write_text(json.dumps(dict(plan, depth=1)))
        check.prove(self.lean, self.lib, valid, inputs)
        assert check.inspect_job(self.lean, self.lib, valid, inputs)["status"] == "verified-full"
        assert 'tablec "cert.json"' in (valid / "Subject.lean").read_text()
        assert 'refineslice listed "slots_0.json" "0"' in (valid / "Part0.lean").read_text()
        # A plain slice or one large reduction proves the same claim.
        (valid / "Chunks.lean").write_text("""import Part0
#check targets_001.left
#check targets_001.right
""")
        check.compile_module(self.lean, self.lib, valid, "Chunks")
        self.place("last.spock", wide.replace("other.credit < 33", "other.credit != (self.credit + 7) % 33"))
        bad, _ = self.job("last-target", "last.spock", "counter", self.home, propose=False)
        for file in ("cert.json", "plan.json", "slots_0.json", "Subject.lean", "Part0.lean"):
            shutil.copyfile(valid / file, bad / file)
        check.compile_module(self.lean, self.lib, bad, "Subject")
        self.rejected("last target breaks step property", "Part0 failed", check.compile_module,
                      self.lean, self.lib, bad, "Part0")
        assert "(kernel)" in (bad / "Part0.log").read_text()
        slots = valid / "slots_0.json"
        hints = json.loads(slots.read_text())
        row = hints["slots"][0]
        assert len(row) == 16 and row[:8] == row[8:]
        row.pop()
        slots.write_text(json.dumps(hints))
        (valid / "Part0.olean").unlink()
        self.rejected("missing duplicate slot", "Part0 failed", check.compile_module,
                      self.lean, self.lib, valid, "Part0")
        assert "(kernel)" in (valid / "Part0.log").read_text()

        # When even one command is expensive, both the middle row and
        # the original separator still have to pass the step checks.
        split, inputs = self.job("split-targets", "targets.spock", "counter", self.home)
        (split / "plan.json").write_text(json.dumps(dict(plan, depth=1, ms=10**12)))
        check.prove(self.lean, self.lib, split, inputs)
        assert check.inspect_job(self.lean, self.lib, split, inputs)["status"] == "verified-full"
        slots = split / "slots_0.json"
        original = slots.read_bytes()
        for name, module in (("middle", "Part0a"), ("separator", "Part0b")):
            hints = json.loads(original)
            row = hints["slots"][hints["count"] // 2] if name == "middle" else hints["after"]
            row.pop()
            slots.write_text(json.dumps(hints))
            (split / f"{module}.olean").unlink()
            self.rejected(f"missing {name} target", f"{module} failed", check.compile_module,
                          self.lean, self.lib, split, module)
            assert "(kernel)" in (split / f"{module}.log").read_text()

    def step_slices(self) -> None:
        """The steps of a large closure are proved in the slices of its states. None may be left out."""
        job, inputs = self.job("step-slices", BARRIER, "six")
        plan = json.loads((job / "plan.json").read_text())
        assert plan["route"] == "slots" and plan["steps"], plan
        (job / "plan.json").write_text(json.dumps(dict(plan, depth=2)))
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        # A slice of the states that says nothing about their steps.
        part = (job / "Part01.lean").read_text()
        assert part.count('refineslice listed "slots_01.json" "01"') == 1
        (job / "Part01.lean").write_text(part.replace("refineslice listed ", "slice "))
        for name in ("Part01", "Verify"):
            (job / f"{name}.olean").unlink()
        check.compile_module(self.lean, self.lib, job, "Part01")
        self.rejected("a slice without its steps", "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
        assert "c_01" in (job / "Verify.log").read_text(), (job / "Verify.log").read_text()

        # The last two choices of init produce no state. Checking the
        # resulting list alone would not detect a missing final choice.
        text = COUNTER.format(step="self.credit", bound="self.credit < 65")
        text = text.replace("State { credit: 7 }", "any n in 0..=66 { require n < 65; State { credit: n } }")
        text = text.replace("    fn low", "    fn same(self, next: State) -> Bool { self.credit == next.credit }\n    fn low")
        text = text.replace("deadlock = false;", "step_properties = [State::same]; deadlock = false;")
        self.place("choices.spock", text)
        job, inputs = self.job("step-starts", "choices.spock", "counter", self.home)
        plan = json.loads((job / "plan.json").read_bytes())
        assert plan["route"] == "slots" and plan["listedSteps"] and plan["states"] == 65, plan
        (job / "plan.json").write_text(json.dumps(dict(plan, depth=2, loads=[[32, 32], [35, 33]])))
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        for module in ("Bound", "Subject"):
            self.recompiled("missing last choice in " + module, job, module,
                            "first context.base.starts 32 35 32 33", "first context.base.starts 32 34 32 33", "(kernel)")

        # The same within a constraint, which excludes the step from 70 to 71. The properties judge it anyway.
        text = COUNTER.format(step="if self.credit < 90 { self.credit + 1 } else { 7 }", bound="self.credit <= 71")
        text = text.replace("<= 8", "<= 70").replace("    fn low", "    fn turns(self, next: State) -> Bool { {} }\n    fn low")
        text = text.replace("deadlock = false;", "constraints = [State::low]; step_properties = [State::turns];"
                            " deadlock = false;")
        for name, body in (("turning", "next.credit == self.credit + 1"), ("turned", "next.credit <= 70")):
            (self.home / f"{name}.spock").write_text(text.replace("{ {} }", f"{{ {body} }}"))
        covered = dict(position=4, names=["turns"])
        job, _ = self.job("held-steps", "turning.spock", "counter", self.home)
        assert json.loads((job / "plan.json").read_text())["route"] == "slotsC"
        held = self.run("turning.spock", "counter", "verified-full-constrained", cwd=self.home)
        assert held["step_properties"] == covered and held["scope"]["constraints"] == [["constraints", 3]], held
        stopped = self.run("turned.spock", "counter", "refuted", cwd=self.home)
        assert (stopped["failure"], stopped["states"]) == (STEP_SLOT, 65), stopped

    def exported(self, source: str, model: str, *args: str, cwd: Path = ROOT) -> dict | None:
        """What the binary sends to `check.py` as the engine's answer."""
        return self.sent(source, model, *args, cwd=cwd)["engine"]

    def sent(self, source: str, model: str, *args: str, cwd: Path = ROOT) -> dict:
        """The whole request."""
        return json.loads(self.request(source, model, *args, cwd=cwd))

    def request(self, source: str, model: str, *args: str, cwd: Path = ROOT) -> bytes:
        """The same as the bytes that a receipt names by their digest."""
        with tempfile.TemporaryDirectory(dir=self.home) as tmp:
            fake = Path(tmp) / "python3"
            fake.write_text(f"#!/bin/sh\ncat > '{tmp}/request'\n"
                            "echo '{\"status\":\"unverified\",\"reason\":\"captured\"}'\n")
            fake.chmod(0o755)
            assert self.run(source, model, "unverified", CONSENT, *args, cwd=cwd,
                            PATH=tmp + os.pathsep + os.environ["PATH"])["reason"] == "captured"
            return (Path(tmp) / "request").read_bytes()

    def tampered(self, name: str, edit: str, why: str, source: str, model: str, *args: str, cwd: Path = ROOT) -> None:
        """Change the result of the real checker on its way back. `edit` is about `result`, and `raw` is the request.
        The binary must withhold it."""
        with tempfile.TemporaryDirectory(dir=self.home) as tmp:
            fake = Path(tmp) / "python3"
            fake.write_text(f"""#!{sys.executable}
import hashlib, json, subprocess, sys
raw = sys.stdin.buffer.read()
result = json.loads(subprocess.run([sys.executable, *sys.argv[1:]], input=raw, stdout=subprocess.PIPE).stdout)
{edit}
print(json.dumps(result))
""")
            fake.chmod(0o755)
            withheld = self.run(source, model, "unverified", CONSENT, *args, cwd=cwd,
                                PATH=tmp + os.pathsep + os.environ["PATH"])
            assert withheld["reason"] == why, (name, withheld)
            print(name, "withheld:", why, flush=True)

    def full_job(self, name: str, source: str, model: str, cwd: Path = ROOT, **request: object) -> tuple[Path, dict]:
        """A job with its proof, which the gate accepts."""
        job, inputs = self.job(name, source, model, cwd, **request)
        check.prove(self.lean, self.lib, job, inputs)
        check.inspect_job(self.lean, self.lib, job, inputs)
        return job, inputs

    def dispatch(self) -> None:
        """One statement for each source and its evidence. No receipt goes through for another statement, for another
        request, or for more than what is proved."""
        source, step, refine = "SourceStatementV11.Claim", "StepStatementV11.Claim", "RefineStatementV11.Claim"
        for path, model, status, statement in [
                (LOST, "one_proc", "verified-full", source), (SEATS, "first_booking_wins", "verified-full", step),
                (MAPS, "capped", "verified-full", refine),
                (FERRY, "recurring_windows", "verified-full", "TemporalStatementV11.Claim"),
                (RELEASE, "reviewed_release", "verified-full", "PastStatementV11.Claim"),
                (ROUTES, "can_wait_forever", "verified-full", "BranchStatementV11.Claim"),
                (COIN, "fair_coin", "verified-full", "ProbStatementV11.Claim"),
                (CONFINED, "known", "verified-full-constrained", "ConfinedStatementV11.Claim"),
                ("formal/experimental/f0/frontend/v11_recurrence/controls.spock", "finished",
                 "verified-full-constrained", "RecurrenceStatementV11.Claim"),
                (FAIRLY, "arrives", "verified-full", "FairRefineStatementV11.Claim"),
                (MAIL, "hr", "verified-full", "ComposeStatementV11.Claim"),
                (RING, "fifo", "verified-full", "ComposeStatementV11.ImportClaim"),
                (MUSEUM, "ticketed_entry", "verified-full", "OrbitStatementV11.Claim"),
                (PRISONER, "solo", "verified-full", "BehaviorStatementV11.Claim"),
                (RING, "live", "verified-full", "PlacedBehaviorStatementV11.Claim"),
                (MEANING, "divided", "assumptions-checked", "AssumeStatementV11.Claim")]:
            self.run(path, model, status)
            assert self.stated[path, model] == statement, (path, model, self.stated[path, model])
            self.tampered(f"{model} by another statement", "result['receipt']['statement'] = "
                          + repr(source if statement != source else step), "swapped statement", path, model)
            self.tampered(f"{model} for another request", "result['receipt']['request'] = '0' * 64", "stale receipt",
                          path, model)
            self.tampered(f"{model} without a receipt", "del result['receipt']", "no receipt", path, model)
        # A part that the proof says nothing of, beside a true claim and its receipt. The binary knows the parts of each
        # statement and takes no others.
        temporal = ("result['temporal'] = dict(request=hashlib.sha256(raw).hexdigest(), properties=[dict(position=1, "
                    "index=0, standing='selected', open=False)])")
        fair = ("result['fair'] = dict(request=hashlib.sha256(raw).hexdigest(), requests=[], fairness=[], vacant=[]); "
                "result['refinements'] = []")
        past = temporal.replace("temporal", "past", 1).replace("open=False", "asks='past', open=False")
        branching = temporal.replace("temporal", "branching", 1).replace("open=False", "asks='branching', open=False")
        chances = temporal.replace("temporal", "chances", 1).replace("open=False", "asks='almost-surely', open=False")
        for path, model in [(MAIL, "hr"), (RING, "fifo"), (BATCH, "calibrated_batch")]:
            for name, forged in [("properties", temporal), ("the past", past), ("branching time", branching), ("chances", chances),
                                 ("fair requests", fair)]:
                self.tampered(f"{name} beside {model}", forged, "parts that no statement has together", path, model)
        self.tampered("a symmetry beside assumptions", "result['symmetry'] = dict(position=0, type='T', states=1)",
                      "parts that no statement has together", MEANING, "divided")
        # The answer to one request, given to another. Only the limit differs.
        good = check.check(self.sent(LOST, "one_proc"))
        self.tampered("the receipt of another request", f"result = {good!r}", "stale receipt", LOST, "one_proc")
        # More than what is proved. Each of these has the receipt of this very request, and of a true statement.
        full = "result = dict(result, status='verified-full'); [result.pop(k, None) for k in ('scope', 'failure', 'states')]"
        for path, model, why in [(FAIR, "unfair_parking", "fair reachability scope drift"),
                                 (LOST, "two_procs", "engine disagrees: it found a violation"),
                                 (FRAMES, "bounded_telemetry", "constraint drift"),
                                 (MUSEUM, "open_door", "symmetry drift")]:
            self.tampered(f"{model} as full", full, why, path, model)
        # A job whose proof is of another statement than the one that the dispatch picks.
        job, inputs = self.full_job("swapped", LOST, "one_proc")
        packet = (job / "packet.json").read_text()
        audit = lambda: check.inspect_job(self.lean, self.lib, job, inputs)  # noqa: E731
        for name, old, new in [("a packet with another statement", source, step),
                               ("a packet for another request", inputs["request"].decode(), "0" * 64)]:
            assert packet.count(old) == 1
            (job / "packet.json").write_text(packet.replace(old, new))
            self.rejected(name, "Audit failed", audit)
            assert "evidence drift" in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()
        (job / "packet.json").write_text(packet)
        verify = (job / "Verify.lean").read_text()
        assert verify.count("theorem verified") == 1 and verify.endswith("end Job\n")
        weaker = (verify.replace("theorem verified", "theorem kept").removesuffix("end Job\n")
                  + "theorem verified : ∃ claim : Prop, claim := ⟨_, kept⟩\nend Job\n")
        (job / "Verify.lean").write_text(weaker)
        inputs["Verify.lean"] = weaker.encode()
        check.compile_module(self.lean, self.lib, job, "Verify")
        self.rejected("a proof of less than the claim", "Audit failed", audit)
        assert "mismatch" in (job / "Audit.log").read_text().lower(), (job / "Audit.log").read_text()
        # The proof of the model that fails has another graph and another outcome.
        self.lend(self.full_job("lender", LOST, "two_procs")[0], job)
        self.rejected("the proof of another job", "Audit failed", audit)

    @classmethod
    def forged_receipts(cls) -> None:
        """Attack the receipt and its pins without relying on the library seal."""
        inputs, name = {"request": b"1" * 64}, "SourceStatementV11.Claim"
        good = dict(request="1" * 64, statement=name)
        check.attested(good, inputs)
        cls.rejected("a stale receipt", "stale receipt", check.attested, dict(good, request="2" * 64), inputs)
        cls.rejected("an unknown statement", "a statement without a review entry", check.attested,
                     dict(good, statement="SourceDraft.Claim"), inputs)
        for entry in check.MANIFESTS:
            check.attested(dict(good, statement=entry), inputs)
        kept = check.STATEMENTS
        altered = json.loads((kept / "p1.json").read_text())
        altered["inputs"][str(check.SOURCES["V11System"].resolve().relative_to(ROOT))]["sha256"] = "0" * 64
        with tempfile.TemporaryDirectory() as tmp:
            try:
                check.STATEMENTS = Path(tmp)
                (check.STATEMENTS / "p1.json").write_text(json.dumps(altered))
                cls.rejected("a statement that changed since it was listed", "stale statement pins",
                             check.attested, good, inputs)
            finally:
                check.STATEMENTS = kept

    def writers(self) -> None:
        """The compiled writer proposes, and the kernel decides. Whatever it leaves or does, no proof comes of it unless
        its certificate is one."""
        costs = self.home / "costs.jsonl"
        assert self.run(REGULAR, "eight", "verified-full", SPOCK_SOURCE_COSTS=str(costs))["engine"] == "induction"
        [row] = map(json.loads, costs.read_text().splitlines())
        # The proposer is one of the processes of the proposal.
        assert row["status"] == "verified-full" and row["proposal"]["processes"] == 3, row
        assert (row["route"], row["reason"], row["statement"]) == (
            "proposed", "-", "SourceStatementV11.Claim"), row
        assert row["audit"]["processes"] == 1 and row["replay"]["processes"] > 2, row
        assert all(row[k]["cpu_s"] > 0 for k in ("proposal", "replay", "audit")), row
        assert max(row[k]["peak_mb"] for k in ("proposal", "replay", "audit")) <= check.JOB_MEMORY, row
        print("costs", row, flush=True)

        # The largest model with a proof has one only from its fixture.
        job, inputs = self.job("barriers", BARRIERS, "six", engine=PAST, fixture=self.fixture(BARRIERS, "six"))
        cert = json.loads((job / "sym.json").read_text())
        other, _ = self.job("barriers-other", self.added(SIMPLE), "eight", self.home, engine=PAST)
        foreign = json.loads((other / "sym.json").read_text())
        head, tail = cert["hint"][:4], cert["hint"][5:]
        for name, edit in [("barriers without predicates", dict(cert, hint=[*head, [], *tail])),
                           ("barriers with another model's step", dict(cert, step=foreign["step"])),
                           ("barriers with an empty map", dict(cert, map0=[])),
                           ("barriers with another map constructor", dict(cert, map0=[1, *cert["map0"][1:]]))]:
            broken = self.home / "jobs" / name.replace(" ", "-")
            shutil.copytree(job, broken)
            (broken / "sym.json").write_text(json.dumps(edit))
            try:
                check.prove(self.lean, self.lib, broken, dict(inputs))
            except ValueError as error:
                # Splitting the proof reads the map fields before Lean sees the constructor.
                if edit["map0"] != []:
                    raise
                assert check.stopped(error) == "checker unavailable or malformed evidence"
                print(name, "rejected:", check.stopped(error), flush=True)
            except check.Refusal as error:
                if edit["map0"] and edit["map0"][0] == 1:
                    assert "MapCert has no such constructor" in (broken / "Subject.log").read_text(), error
                print(name, "rejected:", error, flush=True)
            else:
                raise AssertionError(name)
            assert not (broken / "Verify.olean").exists(), name

        eight = self.added(SIMPLE)
        model_offset = (self.home / eight).read_bytes().index(b"model eight")
        request = dict(graph=self.graph(eight, self.home), model="eight", consent=True, limit=2000, engine=PAST)
        assert self.finite(request)["status"] == "verified-full"
        true = check.writer
        for name, script, why in [
                ("a writer that leaves nothing", "", "no symbolic certificate: the writer left none"),
                ("a writer that leaves a link", 'ln -s ../packet.json "$5"', "no symbolic certificate: the writer left none"),
                ("a writer that fails", "echo 'uncaught exception: no'; exit 1", "no symbolic certificate: no"),
                ("a writer of something else", 'echo "{}" > "$5"', "checker unavailable or malformed evidence"),
                ("a writer that edits the source", '"$REAL" "$@" && echo "{}" > ../graph.json', None),
                ("a writer that edits the claim", """"$REAL" "$@" && sed -i '' 's/"omitted":\\[\\]/"omitted":[["expect",1]]/' ../packet.json""", None)]:
            program = self.home / "rogue"
            program.write_text(f"#!/bin/sh\nREAL='{true(self.lean, self.lib)}'\n{script}\n")
            program.chmod(0o755)
            check.writer = lambda *_: program
            try:
                result = self.finite(request)
            except (ValueError, KeyError, TypeError):
                result = dict(status="unverified", reason="checker unavailable or malformed evidence")
            finally:
                check.writer = true
            assert result["status"] == "unverified" and (why is None or result["reason"] == why), (name, result)
            print(name, "rejected:", result["reason"], flush=True)

        # An attempt ends, and says why. No other one follows it.
        hoard = f"exec '{sys.executable}' -c 'import time; kept = b\"x\" * (300 << 20); time.sleep(600)'"
        program, attempt = self.home / "rogue", check.attempt
        mute, brief = self.home / "mute-ps", self.home / "brief-ps"
        mute.write_text("#!/bin/sh\necho 'unknown option' >&2\nexit 1\n")
        brief.write_text(f'#!/bin/sh\n[ -e "{brief}.asked" ] && {{ echo "unknown option" >&2; exit 1; }}\n'
                         f'touch "{brief}.asked"\necho 1024\n')
        for script in (mute, brief):
            script.chmod(0o755)
        for name, limit, script, why in [
                ("a writer that does not end", dict(WRITER_SECONDS=1), "while :; do :; done",
                 "no symbolic certificate: the writer reached its limit of 1 CPU seconds"),
                ("a writer that takes all memory", dict(WRITER_MEMORY=200), hoard,
                 "no symbolic certificate: the writer reached its limit of 200 MB"),
                ("a writer that nobody can watch", dict(PS=str(self.home / "no-ps")), "echo started; exit 1",
                 f"no limit of memory: {self.home / 'no-ps'} does not run"),
                ("a writer that is watched by another ps", dict(PS=str(mute)), "echo started; exit 1",
                 f"no limit of memory: {mute} does not say what a process holds"),
                ("a writer that is watched for a moment", dict(PS=str(brief)), "exec sleep 600",
                 f"no limit of memory: {brief} does not say what a process holds"),
                ("a proof that takes too long", dict(ATTEMPT_SECONDS=0), '"$REAL" "$@"',
                 f"no symbolic proof: {check.OVERSPENT} before Subject (model setup) for model eight at {eight} byte {model_offset}")]:
            program.write_text(f"#!/bin/sh\nREAL='{true(self.lean, self.lib)}'\n{script}\n")
            kept, asked = {k: getattr(check, k) for k in limit}, []
            check.writer = lambda *_: program
            check.attempt = lambda *args, **more: asked.append(name) or attempt(*args, **more)
            try:
                for key, value in limit.items():
                    setattr(check, key, value)
                result = self.finite(request)
            finally:
                check.writer, check.attempt = true, attempt
                for key, value in kept.items():
                    setattr(check, key, value)
            assert (result["status"], result["reason"], len(asked)) == ("unverified", why, 1), (name, result, asked)
            print(name, "stopped:", result["reason"], flush=True)

    def imported(self) -> None:
        """Effects and generic functions of other files, by way of one flat file. Each place has its source."""
        for source, model, status, handled in [
                (RING, "bag", "verified-full", ["Bag"]), (RING, "fifo", "verified-full", ["Fifo"]),
                (RING, "lossy", "verified-full", ["Lossy"])]:
            found = self.run(source, model, status, CONSENT)
            origins = found["imports"]["origins"]
            assert origins and all(set(o) <= {"entry", "value", "given"} for o in origins), found
            assert [h["handler"] for h in found.get("handlers", [])] == handled, found
        # A struct pattern in a `let`, which the front end reads by a feature of its own. This source is one file.
        whole = self.run(ORDERS, "validated_orders", "verified-full")
        assert "imports" not in whole, whole
        assert self.run(ORDERS, "unchecked_discount", "refuted", CONSENT)["failure"] == SLOT
        self.tampered("a place without a source", "result['imports']['origins'] = result['imports']['origins'][:1]",
                      "import drift", RING, "live")
        self.tampered("a place in another file", "result['imports']['origins'][0] = "
                      "dict(value=dict(file='other.spock', index=0))", "import drift", RING, "fifo")
        self.tampered("a claim without its flat file", "del result['imports']", "swapped statement", RING, "fifo")

    def behaving(self) -> None:
        """One reading of the fairness, with its binders and views, for properties and requests at once."""
        for model, states in [("solo", 2), ("solo_light_unknown", 4), ("three", 16), ("three_light_unknown", 62)]:
            found = self.run(PRISONER, model, "verified-full")
            behavior = found["behavior"]
            assert [p["open"] for p in behavior["properties"]] == [False] and not behavior["vacant"], found
            assert behavior["fairness"], (states, found)
        # 214 states, and a product of 1,002 arcs, which is near the limit on them.
        assert "scope" not in self.run(PRISONERS, "four", "verified-full")
        # The delivery is fair, so the abstract ring's arrival is. Without the one there is no word on the other.
        live = self.run(RING, "live", "verified-full")
        [asked] = live["behavior"]["requests"]
        assert not asked["open"] and "selected" in asked["standing"], live
        lone = self.home / "effects"
        shutil.copytree(ROOT / "spock/examples/effects", lone, dirs_exist_ok=True)
        text = (lone / "token_ring.spock").read_text()
        fair = "    fairness = [weakly_fair(State::deliver)];\n"
        assert text.count(fair) == 1
        (lone / "token_ring.spock").write_text(text.replace(fair, ""))
        result = subprocess.run([self.binary, "check", "effects/token_ring.spock", "--model", "live",
                                 "--experimental-source-certificate", CONSENT], cwd=self.home, stdout=subprocess.PIPE)
        without = json.loads(result.stdout)["result"]
        assert without["status"] in ("refuted", "verified-projected"), without
        if without["status"] == "refuted":
            assert "fairnessFalse" in without["failure"], without
        else:
            assert without["scope"]["pending"], without
        behavior = "result['behavior']"
        for name, edit, why in [
                ("a stale behavior", f"{behavior}['request'] = '0' * 64", "stale fairness receipt"),
                ("an open property as full", f"{behavior}['properties'][0]['open'] = True", "fairness drift"),
                ("one property more", f"{behavior}['properties'] *= 2", "property drift"),
                ("a clause for nothing", f"{behavior}['vacant'] = [dict(position=4, index=0)]", "fairness scope drift"),
                ("a lasso beside a proof", f"{behavior}['lasso'] = dict(states=[dict(x=0)], back=None)", "lasso drift")]:
            self.tampered(name, edit, why, PRISONER, "solo")

    def orbits(self) -> None:
        """A claim that covers the symmetry of its model, from one representative of each orbit."""
        safe = self.run(MUSEUM, "ticketed_entry", "verified-full")
        assert (safe["symmetry"]["states"], safe["engine"]) == (7, "finite"), safe
        bad = self.run(MUSEUM, "open_door", "refuted", CONSENT)
        assert (bad["failure"], bad["states"]) == (SLOT, 4) and "states" not in bad["symmetry"], bad
        assert [x for x, _ in bad["scope"]["omitted"]] == ["expect"], bad
        for name, edit, why in [("no symmetry in a full claim", "del result['symmetry']", "swapped statement"),
                                ("no states", "result['symmetry']['states'] = 0", "symmetry drift"),
                                ("another type", "result['symmetry']['type'] = 'Other'", "symmetry drift")]:
            self.tampered(name, edit, why, MUSEUM, "ticketed_entry")
        job, inputs = self.job("orbit", MUSEUM, "ticketed_entry")
        assert json.loads((job / "plan.json").read_text())["route"] == "orbit"
        cert = json.loads((job / "orbit.json").read_text())
        for name, edit in [("a representative less", dict(cert, reps=cert["reps"][1:])),
                           ("fewer states than there are", dict(cert, count=cert["count"] - 1)),
                           ("no starts", dict(cert, starts=[]))]:
            broken = self.home / "jobs" / f"orbit {name}".replace(" ", "-")
            shutil.copytree(job, broken)
            (broken / "orbit.json").write_text(json.dumps(edit))
            self.rejected(name, "Verify failed", check.prove, self.lean, self.lib, broken, dict(inputs))
            assert not (broken / "Verify.olean").exists(), name
        # Without the symmetry the older claim is still there, and it says what it leaves out.
        older = check.attempt(self.lean, self.lib, self.sent(MUSEUM, "ticketed_entry"), plain=True)
        assert older["status"] == "verified-projected" and "symmetry" not in older, older
        assert [x for x, _ in older["scope"]["omitted"]] == ["symmetry"], older

    def rankings(self) -> None:
        """Matching spec and property rankings settle both. A property proof alone stays projected."""
        full = self.run(RINGS, "small_live", "verified-full-constrained", keep_receipt=True)
        assert full["receipt"]["statement"] == "SpecRankStatementV11.Claim", full
        assert full["spec_rank"]["property"] == [11, [1, "liveness"]], full

        # Change only the spec rank in a temporary copy. The property rank at index 1 still works.
        source = (ROOT / RINGS).read_text()
        spec = "ranking(async_termination_detection::main, [(State::rank,"
        assert spec in source
        (self.home / "ranking").mkdir()
        projected = "ranking/ewd998.spock"
        self.place(projected, source.replace(spec, spec.replace("::rank", "::round"), 1))
        imported = (ROOT / RINGS).with_name("async_termination_detection.spock")
        self.place(f"ranking/{imported.name}", imported.read_text())
        found = self.run(projected, "small_live", "verified-projected", CONSENT, cwd=self.home)
        assert found["engine"] == "induction" and found["ranking"]["property"] == "liveness", found
        assert found["ranking"]["index"] == 1, found
        assert [x for x, _ in found["scope"]["omitted"]] == ["refines", "rankings"], found
        assert found["inductive"] == dict(position=8, names=["type_ok", "inv", "qb"]), found
        assert len(found["scope"]["pending"]) == 1, found
        denied = self.run(projected, "small_live", "unverified", cwd=self.home)
        assert denied["reason"].startswith(CONSENT_REQUIRED), denied
        for name, edit, why in [
                ("a ranking as full", "result['status'] = 'verified-full'; del result['scope']", "refinement drift"),
                ("the other ranking", "result['ranking']['index'] = 0", "ranking drift"),
                ("no other ranking open", "result['scope']['omitted'].pop()", "ranking scope drift"),
                ("the property without its ranking", "del result['ranking']", "swapped statement")]:
            self.tampered(name, edit, why, projected, "small_live", cwd=self.home)
        job, inputs = self.job("ranking", RINGS, "small_live", engine=PAST)
        rank = json.loads((job / "rank.json").read_text())
        # Its three parts say why the property waits, why the helper stays enabled, and why each step of it lowers the rank.
        # Each has its proof and the pieces that this one refers to.
        kind, rest, near, lower = rank["rank"]
        whole, sums = json.dumps(lower), "[[-1, 6], [-1, 13]]"
        assert sums in whole
        for name, parts in [("a ranking without the pieces of its first part", [[*rest[:2], []], near, lower]),
                            ("a ranking without the pieces of its second part", [rest, [*near[:2], []], lower]),
                            ("a ranking with another sum of inequalities",
                             [rest, near, json.loads(whole.replace(sums, "[[1, 6], [-1, 13]]"))])]:
            edit = dict(rank, rank=[kind, *parts])
            assert edit != rank, name
            broken = self.home / "jobs" / name.replace(" ", "-")
            shutil.copytree(job, broken)
            (broken / "rank.json").write_text(json.dumps(edit))
            try:
                check.prove(self.lean, self.lib, broken, dict(inputs))
            except check.Refusal as error:
                failed = str(error).removesuffix(" failed")
                print(name, "rejected:", error, flush=True)
            else:
                raise AssertionError(name)
            assert "(kernel)" in (broken / f"{failed}.log").read_text(), (broken / f"{failed}.log").read_text()
            assert not (broken / "Verify.olean").exists()

    def temporal(self) -> None:
        """A claim that decides a property says so by its occurrence. Every other one leaves the setting open."""
        run, home = self.run, self.home
        # The three targets. A property that holds leaves nothing open, so no consent is asked.
        for source, model, at in [(FERRY, "recurring_windows", 3), (CONSENSUS, "live", 5)]:
            full = run(source, model, "verified-full")
            digest = full["temporal"].pop("request")
            assert full == dict(status="verified-full", engine="finite", semantics="v1.1",
                                temporal=dict(properties=judged(True, position=at))), full
            assert digest == sha256(self.request(source, model).replace(b'"consent":true', b'"consent":false')).hexdigest()
        scope = dict(omitted=[["expect", 5]], constraints=[], pending=[])
        denied = run(FERRY, "windows_missed", "unverified")
        assert denied["reason"].startswith(CONSENT_REQUIRED) and denied["scope"] == scope
        missed = run(FERRY, "windows_missed", "refuted", CONSENT)
        assert missed["temporal"].pop("request") == sha256(self.request(FERRY, "windows_missed")).hexdigest()
        windows = dict(states=[dict(phase="Closed"), dict(phase="Open")], back=0)
        assert missed == dict(status="refuted", engine="finite", semantics="v1.1", scope=scope, failure=broken(3), states=2,
                              temporal=dict(properties=judged(True), lasso=windows)), missed

        # The fairness is part of the claim, clause by clause. One change to it, and the answer is another one.
        weak = "fairness = [weakly_fair(State::turn), weakly_fair(State::sail)];"
        strong = "fairness = [weakly_fair(State::turn), strongly_fair(State::sail)];"
        for name, model, edit, status, lasso in [
                ("no-turn", "windows_missed", (weak, "fairness = [weakly_fair(State::sail)];"), "refuted",
                 dict(states=[dict(phase="Closed")], back=None)),
                ("strong-sail", "windows_missed", (weak, strong), "verified-projected", None),
                ("weak-sail", "recurring_windows", (strong, weak), "refuted", windows),
                ("no-sail", "recurring_windows", (strong, "fairness = [weakly_fair(State::turn)];"), "refuted", windows)]:
            text = (ROOT / FERRY).read_text()
            assert text.count(edit[0]) == 1
            self.place(f"{name}.spock", text.replace(*edit))
            found = run(f"{name}.spock", model, status, CONSENT, cwd=home)
            assert found["temporal"]["properties"] == judged(True) and found["temporal"].get("lasso") == lasso, found
        self.mutate("unfair.spock", CONSENSUS, ("    fairness = [weakly_fair(State::next)];\n", ""))
        assert run("unfair.spock", "live", "refuted", cwd=home)["temporal"]["lasso"]["back"] is None

        # Every kind of property and of fairness, on the machines of the Lean controls.
        for model, position, states, back in [
                ("late", 3, 2, 0), ("idle", 2, 1, None), ("subcycle", 3, 2, 0), ("leads_late", 3, 2, 0),
                ("recurs", 3, 3, None), ("trapped_fails", 3, 1, None),
                # The engine shows only a prefix here, and Lean finds the behavior through it.
                ("invariant_fails", 3, 3, None), ("initial_fails", 3, 3, None), ("partly", 3, 3, None)]:
            found = run(FAIRNESS, model, "refuted")
            assert (found["failure"], found["states"]) == (broken(position), states), found
            assert found["scope"]["omitted"] == [] and found["temporal"]["lasso"]["back"] == back, found
        for model, count in [("arrives", 1), ("leads", 1), ("leads_first", 1), ("other_name", 1), ("named_fairness", 1),
                             ("stays", 1), ("initial", 1), ("stability", 1), ("inline", 2), ("connected", 1),
                             ("faulty_elsewhere", 1), ("refines", 1)]:
            assert run(FAIRNESS, model, "verified-full")["temporal"]["properties"] == judged(*[True] * count)
        # A failure decides one property, and the others stay open with their fairness.
        twice = run(FAIRNESS, "twice", "refuted", CONSENT)
        assert twice["failure"] == broken(3, 1) and twice["scope"]["omitted"] == OPEN, twice
        assert twice["temporal"]["properties"] == judged(False, True, False), twice
        # `bound` has a binder around its temporal operator, which only the behavior reading expands. So the whole request
        # goes by that reading: the two about steps stay open, and both others are judged.
        some = run(FAIRNESS, "pending", "verified-projected", CONSENT)
        assert self.stated[FAIRNESS, "pending"] == "BehaviorStatementV11.Claim", some
        assert some["scope"]["omitted"] == OPEN and "temporal" not in some, some
        listed = some["behavior"]["properties"]
        assert [(e["position"], e["index"], e["open"]) for e in listed] == [
            (3, 0, True), (3, 1, True), (3, 2, False), (3, 3, False)], some
        assert all("unsupported" in e["standing"] for e in listed[:2]), some
        assert [e["standing"] for e in listed[2:]] == ["selected"] * 2, some
        # A fair refinement that fails decides that request alone. The property stays open with the fairness.
        fair = run(FAIRNESS, "refines_fair", "refuted", CONSENT)
        assert fair["failure"] == {"fairnessFalse": dict(position=5, index=0, clause=0)} and fair["states"] == 3, fair
        assert said_of(fair) == ["fair"] and "temporal" not in fair, fair
        assert fair["scope"] == dict(omitted=OPEN, constraints=[], pending=[]), fair

        # No credit where no fair behavior goes on from a reachable state, where an atom has no value, and where Lean
        # has no meaning for the fairness or the view.
        for model in ["trapped", "trapped_invariant", "faulty", "faulty_fairness"]:
            assert run(FAIRNESS, model, "unverified")["reason"].startswith(CONSENT_REQUIRED)
            left = run(FAIRNESS, model, "verified-projected", CONSENT)
            assert "temporal" not in left and [k for k, _ in left["scope"]["omitted"]][:2] == ["fairness", "properties"], left
        # A constraint on the states, or on the steps, has the statement that is about those.
        for model in ["constrained", "step_constrained"]:
            found = run(FAIRNESS, model, "verified-full-constrained")
            assert "temporal" not in found and within(found) == [("live", True)], found
        # Binders and views in the fairness of a model go by the one reading of it.
        for model, views in [("pending_fairness", []), ("pending_view", [dict(position=2, index=0)])]:
            found = run(FAIRNESS, model, "verified-full")
            assert "temporal" not in found and found["behavior"]["views"] == views, found
            assert [e["open"] for e in found["behavior"]["properties"]] == [False], found
        # Fair ticks and all twelve visits are checked together. A root fair path has its own claim.
        clock = run("spock/specs/hour_clock.spock", "live", "verified-full")
        assert [e["open"] for e in clock["behavior"]["properties"]] == [False, False], clock
        reach = run(FAIR, "fair", "verified-full")
        assert "temporal" not in reach and reach["fair_reach"]["holds"], reach
        # A state, a step and a request that fail come first.
        for model, failure in [("invariant_first", SLOT), ("step_first", STEP_SLOT), ("refinement_first", failing("Step", 5))]:
            first = run(FAIRNESS, model, "refuted", CONSENT)
            assert first["failure"] == failure and "temporal" not in first and first["scope"]["omitted"] == OPEN, first

    def temporal_receipts(self) -> None:
        """The binary withholds a receipt that was changed, or that is about another request."""
        lasso, claim, scope = "lasso drift", "property drift", "property scope drift"
        temporal = "result['temporal']"
        for name, edit, why in [
                ("a stale digest", f"{temporal}['request'] = '0' * 64", "stale temporal receipt"),
                ("a forged closing edge", f"{temporal}['lasso']['back'] = 1", lasso),
                ("a loop that stutters", f"{temporal}['lasso']['back'] = None", lasso),
                ("a loop past the end", f"{temporal}['lasso']['back'] = 7", lasso),
                ("another state", f"{temporal}['lasso']['states'][0] = dict(phase='Across')", lasso),
                ("a longer lasso", f"{temporal}['lasso']['states'].append(dict(phase='Closed'))", lasso),
                ("no lasso", f"del {temporal}['lasso']", lasso),
                ("another count", "result['states'] = 3", lasso),
                ("another property", "result['failure']['propertyFalse']['index'] = 1", claim),
                ("another position", "result['failure']['propertyFalse']['position'] = 4", claim),
                ("another failure", "result['failure'] = 'deadlock'", claim),
                ("an open property", f"{temporal}['properties'][0]['open'] = True", claim),
                ("one property more", f"{temporal}['properties'] *= 2", claim),
                ("no word on the properties", f"del {temporal}", "swapped statement"),
                ("decided and omitted", "result['scope']['omitted'][:0] = [['fairness', 2], ['properties', 3]]", scope),
                ("a failure as a proof", f"del {temporal}['lasso'], result['failure'], result['states']; "
                 "result['status'] = 'verified-projected'", "engine disagrees: it does not find that property 0 holds")]:
            self.tampered(name, edit, why, FERRY, "windows_missed")
        for name, edit, why in [
                ("a stale proof", f"{temporal}['request'] = '0' * 64", "stale temporal receipt"),
                ("a proof of nothing", f"{temporal}['properties'] = []", claim),
                ("a proof of a gap", f"{temporal}['properties'][0]['standing'] = 'constrained'", claim),
                ("a proof without its properties", f"del {temporal}", "swapped statement")]:
            self.tampered(name, edit, why, FERRY, "recurring_windows")
        # A good receipt for the same model under another limit, and for a source with another fairness.
        good = check.check(self.sent(FERRY, "recurring_windows"))
        assert good["status"] == "verified-full" and good["temporal"]["properties"] == judged(True), good
        self.tampered("the receipt of another request", f"result = {good!r}", "stale receipt", FERRY, "recurring_windows")
        # The digest of this request at the top only, over the claim about the other one.
        self.tampered("the claim of another request", f"result = dict({good!r}, receipt=result['receipt'])",
                      "stale temporal receipt", FERRY, "recurring_windows")
        # Credit where no fair behavior goes on. The receipt is about this very request.
        forged = ("result['temporal'] = dict(request=hashlib.sha256(raw).hexdigest(), properties=[dict(position=3, "
                  "index=0, standing='selected', open=False)]); result['scope']['omitted'] = []; "
                  "result['receipt']['statement'] = 'TemporalStatementV11.Claim'")
        for model in ("trapped", "trapped_invariant", "faulty"):
            self.tampered(f"credit for {model}", forged, "engine disagrees: it does not find that property 0 holds",
                          FAIRNESS, model)

    def temporal_boundary(self) -> None:
        """Break the evidence about a property, and what the packet says of it. The kernel and the audit refuse."""
        def refused(name: str, job: Path, inputs: dict, why: str) -> None:
            self.rejected(name, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            log = (job / "Audit.log").read_text()
            assert why in log.lower(), (name, log[:2000])
            (job / "audited.json").unlink(missing_ok=True)

        def write(job: Path, name: str, data: dict) -> None:
            (job / name).write_text(json.dumps(data, separators=(",", ":"), ensure_ascii=False))

        def proposed(name: str, source: str, model: str, engine: dict | None = None) -> tuple[Path, dict]:
            job, inputs = self.job(name, source, model, engine=engine or self.exported(source, model))
            plan = json.loads((job / "plan.json").read_text())
            assert plan["temporal"], (name, plan)
            check.prove(self.lean, self.lib, job, inputs)
            return job, inputs

        def unproved(name: str, job: Path, why: str = "(kernel)") -> None:
            (job / "Verify.olean").unlink(missing_ok=True)
            self.rejected(name, "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
            assert why in (job / "Verify.log").read_text(), (name, (job / "Verify.log").read_text()[:2000])

        # A property that fails.
        job, inputs = proposed("lasso", FERRY, "windows_missed")
        assert json.loads((job / "plan.json").read_text())["route"] == "lasso" and not (job / "cert.json").exists()
        good = json.loads((job / "lasso.json").read_text())
        loop = good["properties"]["3.0"]["lasso"]
        closed, opened = loop["states"]
        across = {"k": 0, "a": [{"k": 2, "a": []}]}
        for name, edit in [("a forged closing edge", dict(back=1)), ("a loop that stutters", dict(back=None)),
                           ("no first state", dict(states=[opened])), ("a state where it holds", dict(states=[closed, opened, across], back=2)),
                           ("only the start", dict(states=[closed], back=None))]:
            write(job, "lasso.json", dict(good, properties={"3.0": dict(lasso=dict(loop, **edit))}))
            unproved(f"lasso, {name}", job)
        for name, edit, why in [("past its end", dict(back=2), "lasso"), ("without states", dict(states=[]), "lasso")]:
            write(job, "lasso.json", dict(good, properties={"3.0": dict(lasso=dict(loop, **edit))}))
            unproved(f"lasso, {name}", job, why)
        write(job, "lasso.json", dict(good, properties={"3.1": dict(lasso=loop)}))
        unproved("lasso, another occurrence", job, "a lasso without a property")
        write(job, "lasso.json", good)
        check.compile_module(self.lean, self.lib, job, "Verify")
        packet = json.loads((job / "packet.json").read_text())
        said = packet["temporal"]
        for name, edit, why in [
                ("a stale digest", dict(temporal=dict(said, request="0" * 64)), "evidence drift"),
                ("another loop", dict(temporal=dict(said, lasso=dict(said["lasso"], back=None))), "evidence drift"),
                ("no loop", dict(temporal=dict(said, lasso=None)), "evidence drift"),
                ("an open property", dict(temporal=dict(said, properties=judged(False))), "evidence drift"),
                ("no properties", dict(temporal=None), "evidence drift"),
                ("another property", dict(failure=broken(3, 1)), "evidence drift"),
                ("no failure", dict(failure=None), "evidence drift"), ("another length", dict(states=3), "evidence drift")]:
            write(job, "packet.json", dict(packet, **edit))
            refused(f"packet, {name}", job, inputs, why)
        write(job, "packet.json", packet)
        # The digest is an input. A packet that agrees with another one is no better.
        (job / "request").write_text("0" * 64)
        write(job, "packet.json", dict(packet, temporal=dict(said, request="0" * 64)))
        self.rejected("a receipt for another request", "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
        assert "evidence drift" in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()
        (job / "request").write_bytes(inputs["request"])
        write(job, "packet.json", packet)
        for extra, why in [("cert", "two certificates"), ("temporal", "proofs beside a lasso")]:
            write(job, f"{extra}.json", good)
            refused(f"a lasso and {extra}.json", job, inputs, why)
            (job / f"{extra}.json").unlink()
        assert check.inspect_job(self.lean, self.lib, job, inputs)["failure"] == broken(3)
        missed = job

        # A step from 0 to 2, which the machine does not have.
        job, _ = proposed("late", FAIRNESS, "late")
        late = json.loads((job / "lasso.json").read_text())
        loop = late["properties"]["3.0"]["lasso"]
        aside = dict(loop["states"][1], a=[2])
        assert aside != loop["states"][1] and loop["back"] == 0, loop
        write(job, "lasso.json", dict(late, properties={"3.0": dict(lasso=dict(loop, states=[loop["states"][0], aside]))}))
        unproved("lasso, a step that is none", job)

        # A property that holds.
        job, inputs = proposed("holds", FERRY, "recurring_windows")
        good = json.loads((job / "temporal.json").read_text())
        proof = good["properties"]["3.0"]["proof"]
        def cut(field: str, at: int) -> list:  # noqa: E306
            return [x for i, x in enumerate(proof[field]) if i != at]
        for name, edit in [
                ("without a way for a state", dict(ways=cut("ways", 0))), ("without a node", dict(nodes=cut("nodes", 0))),
                ("without ways", dict(ways=[])), ("without nodes", dict(nodes=[])),
                ("without a reason", dict(empty=["done"])), ("by the other clause", dict(empty=["weak", *proof["empty"][1:]]))]:
            write(job, "temporal.json", dict(good, properties={"3.0": dict(proof=dict(proof, **edit))}))
            unproved(f"proof {name}", job, "error")
        write(job, "temporal.json", good)
        check.compile_module(self.lean, self.lib, job, "Verify")
        # The proof goes through the theorem that asks for a fair behavior from every state.
        packet = json.loads((job / "packet.json").read_text())
        for name, edit, why in [
                ("a stale digest", dict(temporal=dict(packet["temporal"], request="0" * 64)), "evidence drift"),
                ("a gap", dict(temporal=dict(packet["temporal"], properties=judged("constrained"))), "evidence drift"),
                ("an older claim", dict(temporal=None), "evidence drift")]:
            write(job, "packet.json", dict(packet, **edit))
            refused(f"packet, {name}", job, inputs, why)
        write(job, "packet.json", packet)
        (job / "temporal.json").rename(job / "kept.json")
        refused("a proof without its evidence", job, inputs, "mismatch")
        (job / "kept.json").rename(job / "temporal.json")
        # The theorem of one fairness is none of another. Both models have the same machine and the same formula.
        verify = (job / "Verify.olean").read_bytes()
        shutil.copyfile(missed / "Verify.olean", job / "Verify.olean")
        refused("the refutation of another fairness", job, inputs, "mismatch")
        (job / "Verify.olean").write_bytes(verify)
        for name, claim in [
                ("a closure alone", "TemporalStatementV11.Claim Job.subject Job.model .Full [] none [] "
                 "(TemporalStatementV11.pendingOf Job.subject Job.model .states) answers% .states"),
                ("twice", "TemporalStatementV11.Claim Job.subject Job.model .Full [] none [] "
                 "(TemporalStatementV11.pendingOf Job.subject Job.model (.holds [⟨3, 0⟩, ⟨3, 0⟩])) answers% (.holds [⟨3, 0⟩, ⟨3, 0⟩])"),
                ("the older statement", "SourceStatementV11.Claim Job.subject Job.model .Full [] "
                 "(SourceStatementV11.pendingOf Job.subject Job.model) .safe")]:
            (job / "Forged.lean").write_text(f"import Verify\nexample : {claim} := Job.verified\n")
            self.rejected(f"a claim, {name}", "Forged failed", check.compile_module, self.lean, self.lib, job, "Forged")
            assert "mismatch" in (job / "Forged.log").read_text().lower(), (job / "Forged.log").read_text()
        # The module that finds proofs may not be under one, used or not.
        text = (job / "Verify.lean").read_text()
        inputs["Verify.lean"] = ("import V11TemporalSearch\n" + text).encode()
        (job / "Verify.lean").write_bytes(inputs["Verify.lean"])
        check.compile_module(self.lean, self.lib, job, "Verify")
        refused("the search imported", job, inputs, "second reader or search under")
        inputs["Verify.lean"] = text.encode()
        (job / "Verify.lean").write_text(text)
        check.compile_module(self.lean, self.lib, job, "Verify")
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"

        # The engine's word chooses what to attempt and is never believed. A wrong one costs the credit alone.
        engine = self.exported(FAIRNESS, "trapped")
        assert "temporal" not in engine, engine
        for name, model, forged in [
                ("trapped-holds", "trapped", dict(answers=["holds"])), ("faulty-holds", "faulty", dict(answers=["holds"])),
                ("arrives-fails", "arrives", dict(answers=["fails"])),
                ("arrives-lasso", "arrives", dict(answers=["fails"], lasso=dict(index=0, states=[dict(x=0), dict(x=1)], back=0))),
                ("late-stutters", "late", dict(answers=["fails"], lasso=dict(index=0, states=[dict(x=0), dict(x=1)], back=None))),
                ("late-word", "late", dict(answers=["holds", "holds"])), ("late-none", "late", dict(answers=[]))]:
            told = dict(self.exported(FAIRNESS, model), temporal=forged)
            job, _ = self.job(name, FAIRNESS, model, engine=told)
            plan = json.loads((job / "plan.json").read_text())
            assert not plan["temporal"] and dict(json.loads((job / "scope.json").read_text())["omitted"])["properties"] == 3, (name, plan)
            assert not (job / "lasso.json").exists() and not (job / "temporal.json").exists(), name
        # A proof for a machine on which fair behaviors go on is none for this one.
        arrives, _ = proposed("arrives", FAIRNESS, "arrives")
        job, inputs = self.job("trapped-proof", FAIRNESS, "trapped", engine=engine)
        for name in ("plan", "temporal", "scope", "packet"):
            data = json.loads((arrives / f"{name}.json").read_text())
            write(job, f"{name}.json", dict(data, **({"model": "trapped"} if "model" in data else {})))
        self.rejected("a proof of another machine", "Verify failed", check.prove, self.lean, self.lib, job, inputs)
        assert "(kernel)" in (job / "Verify.log").read_text(), (job / "Verify.log").read_text()

    def past(self) -> None:
        """The properties of the past and the deadlines of the corpus, from the binary, with nothing said of any model. Each
        result lists states, and says that it is finite."""
        run, home = self.run, self.home
        for source, model, asks in [
                (LEASE, "two_changes", [2]), (RELEASE, "reviewed_release", ["past"]), (SHIPPING, "signed_orders", ["past"]),
                (IDIOMS, "clean_native", ["past"] * 4), (IDIOMS, "unhold_ship_native", ["past"])]:
            full = run(source, model, "verified-full")
            assert recalled(full) == asks and set(full["past"]) == {"request", "properties"}, full
            steps = dict(step_properties=dict(position=10, names=[])) if source == IDIOMS else {}
            assert full == dict(status="verified-full", engine="finite", semantics="v1.1", past=full["past"], **steps), full
        for source, model, asks, at, expect, states in [
                (LEASE, "one_change", 1, 2, 3, 4), (RELEASE, "unsigned_release", "past", 3, 4, 3),
                (SHIPPING, "missing_signoff", "past", 3, 5, 3), (IDIOMS, "skip_native", "past", 11, 12, 3),
                (IDIOMS, "revise_ready_native", "past", 11, 12, 5), (IDIOMS, "ship_held_native", "past", 11, 12, 5)]:
            # `expect` is no evidence, so it stays open and needs consent.
            assert run(source, model, "unverified")["reason"].startswith(CONSENT_REQUIRED)
            bad = run(source, model, "refuted", CONSENT)
            assert bad["failure"] == broken(at) and bad["states"] == states and recalled(bad) == [asks], bad
            assert bad["engine"] == "finite" and len(bad["past"]["lasso"]["states"]) == states, bad
            assert bad["scope"] == dict(omitted=[["expect", expect]], constraints=[], pending=[]), bad
        self.unsaid(RELEASE, "unsigned_release", "stage", ["Draft", "Queued", "Published"])

        # One change to the source, under another name, and the answer is another one: the bound of a deadline, a step
        # too many on the way, and the way that merges with the reviewed one.
        bound = "within({}) {{ leads_to(State::requested, State::released) }}".format
        track = "const FAST_TRACK = {};".format
        once = "always(State::published ==> once(State::reviewed))"
        for name, source, model, edits, status, asks in [
                ("sooner", LEASE, "two_changes", [(bound(2), bound(1))], "refuted", 1),
                ("later", LEASE, "one_change", [(bound(1), bound(2))], "verified-projected", 2),
                ("back", LEASE, "two_changes", [("Draining => State { phase: Released }", "Draining => any { "
                 "State { phase: Requested }, State { phase: Released } }")], "refuted", 2),
                ("merged", RELEASE, "reviewed_release", [(track("false"), track("true"))], "refuted", "past"),
                ("apart", RELEASE, "unsigned_release", [(track("true"), track("false"))], "verified-projected", "past"),
                ("previously", RELEASE, "reviewed_release", [(once, once.replace("once", "previously"))], "refuted", "past"),
                ("weak", RELEASE, "reviewed_release", [(once, once.replace("once", "weak_previously"))], "refuted", "past")]:
            found = run(self.mutate(f"{name}.spock", source, *edits), model, status, CONSENT, cwd=home)
            assert recalled(found) == [asks] and found["engine"] == "finite", found

        # The place before. No model of the corpus asks for it. The first state has none, and a stutter makes one, which the
        # engine finds too: the binary withholds a result that it contradicts.
        for model, count in [("first_weak", 1), ("stutter_distinct", 1), ("steady", 5)]:
            full = run(PREVIOUS, model, "verified-full")
            assert recalled(full) == ["past"] * count and full["engine"] == "finite", full
        for model, steps in [("first_strong", ["Off"]), ("stutter_strong", ["Off", "Warm", "On", "On"]),
                             ("stutter_weak", ["Off", "Warm", "On", "On"])]:
            bad = run(PREVIOUS, model, "refuted")
            assert bad["failure"] == broken(2) and recalled(bad) == ["past"] and bad["engine"] == "finite", bad
            assert [s["step"] for s in bad["past"]["lasso"]["states"]] == steps and bad["past"]["lasso"]["back"] is None, bad

        # Properties of the older kind in the same model.
        for model, asks in [("kept", ["older", "past", 2]), ("stepped", ["older", "past", 2]), ("wide", ["older", "past", 2])]:
            full = run(MIXED, model, "verified-full")
            assert recalled(full) == asks and full["engine"] == "finite" and "temporal" not in full, full
            assert ("step_properties" in full) == (model == "stepped"), full
        for model, asks, index in [("fast", [("older", "open"), "past", (2, "open")], 1),
                                   ("late", [("older", "open"), 1, ("past", "open")], 1)]:
            bad = run(MIXED, model, "refuted", CONSENT)
            assert bad["failure"] == broken(5, index) and recalled(bad) == asks, bad
            assert bad["scope"]["omitted"] == [["properties", 5]], bad
        # The older one fails. The claim is an older one, and leaves the other two open.
        first = run(MIXED, "recalled", "refuted", CONSENT)
        assert first["failure"] == broken(5) and "past" not in first, first
        assert [e["open"] for e in first["temporal"]["properties"]] == [False, True, True], first
        # One for each of the three readers. One that none of them reads leaves the other two decided.
        each = run(MIXED, "partly", "verified-full")
        assert recalled(each) == [2, "older", "branching"], each
        partly = run(self.mutate("partly.spock", MIXED, ("within(3) { inevitably(", "within(3) { possibly_fair(")), "partly",
                     "verified-projected", CONSENT, cwd=home)
        assert recalled(partly) == [2, "older", ("older", "open")] and partly["scope"]["omitted"] == [["properties", 5]], partly

        # No credit for a form that has no meaning here, or for a fault that a false guard hides.
        fair = "    fairness = [weakly_fair(State::next)];\n"
        listed = "    properties = [State::respond_in_time];\n"
        for name, source, model, edits, omitted in [
                ("bounded", LEASE, "two_changes", [(bound(2), "within(2) { possibly_fair(State::released) }")], ["properties"]),
                ("hidden_fault", RELEASE, "reviewed_release", [("{ self.stage == Reviewed }",
                 "{ 1 / (if self.stage == Draft { 0 } else { 1 }) == 1 && self.stage == Reviewed }")], ["properties"])]:
            left = run(self.mutate(f"{name}.spock", source, *edits), model, "verified-projected", CONSENT, cwd=home)
            assert "past" not in left and "temporal" not in left, left
            assert sorted(k for k, _ in left["scope"]["omitted"]) == sorted(omitted), left
        # The engine itself takes neither under a fairness or a constraint.
        reviewed, shut = "    properties = [State::review_precedes_release];\n", "    constraints = [State::settled];\n"
        settled = ("impl State {\n", "impl State {\n    fn settled(self) -> Bool { self == self }\n")
        for name, source, model, line in [("deadline", LEASE, "two_changes", listed),
                                          ("past", RELEASE, "reviewed_release", reviewed)]:
            for kind, more in [("fair", fair), ("constrained", shut)]:
                edited = self.mutate(f"{kind}_{name}.spock", source, (line, line + more), settled)
                refused = run(edited, model, "unverified", CONSENT, cwd=home)
                assert refused["reason"].startswith("engine refused: "), refused

    def confined(self) -> None:
        """The properties of models with constraints, as V11Confined says what each kind is about."""
        run = self.run
        full, less = "verified-full-constrained", "verified-projected"
        live, state = ("live", True), ("invariant", True)
        limits = [["constraints", 2]]
        for model, asks in [("known", [state, ("initial", True), live]), ("starts_live", [live]),
                            ("circles", [live, live, ("invariant live", True), live])]:
            found = run(CONFINED, model, full)
            assert within(found) == asks and set(found["confined"]) == {"request", "properties"}, found
            assert found == dict(status=full, engine="finite", semantics="v1.1", confined=found["confined"],
                                 scope=dict(omitted=[], constraints=limits, pending=[])), found
        # A start, a state or a step outside of the constraints is judged, and ends the trace.
        for model, position, asks, trace in [
                ("exits", 3, [state], (0, 1)), ("starts", 3, [("initial", True), ("invariant", False)], (9,)),
                ("circles_out", 4, [state, ("step", False)], (0, 1, 2, 9))]:
            bad = run(CONFINED, model, "refuted", CONSENT)
            assert bad["failure"] == broken(position) and bad["states"] == len(trace) and within(bad) == asks, bad
            assert bad["confined"]["trace"] == [dict(x=x) for x in trace] and "lasso" not in bad["confined"], bad
            assert bad["engine"] == "finite" and bad["scope"]["constraints"] == limits, bad
            assert ("properties" in dict(bad["scope"]["omitted"])) == (len(asks) > 1), bad
        # A behavior stays inside, and may stutter there. A fair one stands alone, also where another state has none.
        for model, position, index, xs, setting in [
                ("stutters", 3, 0, (0,), "constraints"), ("circles_unfair", 4, 0, (0,), "constraints"),
                ("alone", 4, 0, (0,), "constraints"), ("barred", 3, 1, (0, 1, 2), "step_constraints")]:
            bad = run(CONFINED, model, "refuted", CONSENT)
            assert bad["failure"] == broken(position, index) and bad["states"] == len(xs), bad
            assert bad["confined"]["lasso"] == dict(states=[dict(x=x) for x in xs], back=None), bad
            assert "trace" not in bad["confined"] and bad["scope"]["constraints"] == [[setting, 2]], bad
            assert within(bad)[index] == live and [ok for _, ok in within(bad)].count(True) == 1, bad
        # No win where no fair behavior goes on, for a property about the states neither, or where a predicate has no value on
        # an excluded state. The engine itself refuses a model without an admitted start.
        assert run(CONFINED, "empty", "unverified", CONSENT)["reason"].startswith("engine refused: no initial state satisfies")
        for model in ["unfair", "unfair_state", "undefined"]:
            assert run(CONFINED, model, "unverified")["reason"].startswith(CONSENT_REQUIRED)
            left = run(CONFINED, model, less, CONSENT)
            assert "confined" not in left and "temporal" not in left and "properties" in dict(left["scope"]["omitted"]), left
        # What has no meaning here stays open beside what is decided.
        assert run(CONFINED, "unsupported", "unverified")["reason"].startswith(CONSENT_REQUIRED)
        some = run(CONFINED, "unsupported", less, CONSENT)
        assert within(some) == [("unsupported", False), live], some
        assert some["scope"] == dict(omitted=[["fairness", 3], ["properties", 4]], constraints=limits, pending=[]), some
        # Without a constraint it is the older claim.
        free = run(CONFINED, "free", "verified-full")
        assert "confined" not in free and [e["open"] for e in free["temporal"]["properties"]] == [False], free
        # One change to the source, under another name, and the answer is another one. Within a wider constraint the move is
        # taken, so the fair behavior goes on. Where the excluded state is not known, the exit breaks the invariant.
        wider = ("constraints = [State::zero];", "constraints = [State::known];\n    deadlock = false;")
        strict = ("fn known(self) -> Bool { self.x < 10 }", "fn known(self) -> Bool { self.x < 1 }")
        for name, model, edit, status, asks in [
                ("wider", "unfair", wider, full, [live]), ("wider", "unfair_state", wider, full, [state]),
                ("strict", "known", strict, "refuted", [state, ("initial", False), ("live", False)])]:
            found = run(self.mutate(f"confined_{name}.spock", CONFINED, edit), model, status, CONSENT, cwd=self.home)
            assert within(found) == asks and found["engine"] == "finite", found

    def confined_receipts(self) -> None:
        """The binary withholds a receipt about a property within constraints that was changed."""
        said, claim, lasso = "result['confined']", "property drift", "lasso drift"
        first = f"{said}['properties'][0]"
        for name, edit, why in [
                ("a general proof", "result['engine'] = 'induction'", "a claim within constraints that is not finite"),
                ("another part", f"{first}['standing'] = dict(selected=[])", claim),
                ("nothing read", f"{first}['standing'] = dict(unsupported='x')", claim),
                ("no constraint", f"{first}['standing'] = 'free'", claim),
                ("an open property", f"{first}['open'] = True", "property scope drift"),
                ("one property more", f"{said}['properties'] *= 2", claim),
                ("no property", f"{said}['properties'] = []", claim),
                ("a stale digest", f"{said}['request'] = '0' * 64", "stale temporal receipt"),
                ("a behavior", f"{said}['lasso'] = dict(states=[dict(x=0)], back=None)", lasso),
                ("a trace", f"{said}['trace'] = [dict(x=0)]", lasso),
                ("no word on the properties", f"del {said}", "swapped statement")]:
            self.tampered(name, edit, why, CONFINED, "known")
        for name, edit, why in [
                ("another property", "result['failure']['propertyFalse']['index'] = 1", claim),
                ("another failure", "result['failure'] = 'deadlock'", claim),
                ("another count", "result['states'] = 4", lasso), ("no trace", f"del {said}['trace']", lasso),
                ("a shorter trace", f"{said}['trace'].pop()", lasso),
                ("the older part too", f"result['temporal'] = dict(request={said}['request'], properties=[])",
                 "parts that no statement has together"),
                ("a failure as a proof", f"del {said}['trace'], result['failure'], result['states']; "
                 "result['status'] = 'verified-full-constrained'",
                 "engine disagrees: it does not find that property 0 holds")]:
            self.tampered(f"exit, {name}", edit, why, CONFINED, "exits")
        for name, edit, why in [
                ("a forged closing edge", f"{said}['lasso']['back'] = 0", lasso),
                ("another state", f"{said}['lasso']['states'] = [dict(x=1)]", lasso),
                ("as a trace", f"{said}['trace'] = {said}.pop('lasso')['states']", lasso)]:
            self.tampered(f"behavior, {name}", edit, why, CONFINED, "stutters")
        # Credit where no fair behavior goes on. The receipt is about this very request.
        for model, part in (("unfair", "live"), ("unfair_state", "invariant"), ("undefined", "invariant")):
            forged = ("result = dict(result, status='verified-full-constrained', confined=dict("
                      "request=hashlib.sha256(raw).hexdigest(), properties=[dict(position=3, index=0, "
                      f"standing=dict(selected=['{part}']), open=False)])); result['scope']['omitted'] = []; "
                      "result['receipt']['statement'] = 'ConfinedStatementV11.Claim'")
            self.tampered(f"credit for {model}", forged, "engine disagrees: it does not find that property 0 holds",
                          CONFINED, model)

    def confined_boundary(self) -> None:
        """Break the evidence about a property within constraints, and what the packet says of it. The kernel and the audit
        refuse."""
        def write(job: Path, name: str, data: dict) -> None:
            (job / f"{name}.json").write_text(json.dumps(data, separators=(",", ":"), ensure_ascii=False))

        def read(job: Path, name: str) -> dict:
            return json.loads((job / f"{name}.json").read_text())

        def proposed(name: str, model: str, route: str) -> tuple[Path, dict]:
            job, inputs = self.job(name, CONFINED, model, engine=self.exported(CONFINED, model))
            plan = read(job, "plan")
            assert plan["confined"] and not plan["temporal"] and not plan["past"] and plan["route"] == route, (name, plan)
            check.prove(self.lean, self.lib, job, inputs)
            return job, inputs

        def refused(name: str, job: Path, inputs: dict, why: str) -> None:
            self.rejected(name, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            log = (job / "Audit.log").read_text()
            assert why in log.lower(), (name, log[:2000])
            (job / "audited.json").unlink(missing_ok=True)

        def unproved(name: str, job: Path, why: str = "(kernel)") -> None:
            (job / "Verify.olean").unlink(missing_ok=True)
            self.rejected(name, "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
            assert why in (job / "Verify.log").read_text(), (name, (job / "Verify.log").read_text()[:2000])

        # Three properties that hold.
        job, inputs = proposed("within", "known", "whole")
        good = read(job, "confined")
        proofs = good["properties"]
        assert set(proofs) == {"3.0", "3.1", "3.2"}, good
        [dead] = proofs["3.2"]["kept"]["dead"]
        for name, at, edit in [
                ("no way on", "3.0", dict(ways=[])), ("a proof that is not asked for", "3.0", dict(dead=[dead])),
                ("no proof of its part", "3.2", dict(dead=[])), ("without an arc", "3.2", dict(dead=[dict(dead, arcs=[])])),
                ("without a node", "3.2", dict(dead=[dict(dead, nodes=[])]))]:
            write(job, "confined", dict(good, properties=dict(proofs, **{at: dict(kept=dict(proofs[at]["kept"], **edit))})))
            unproved(f"within constraints, {name}", job)
        write(job, "confined", good)
        check.compile_module(self.lean, self.lib, job, "Verify")
        packet = read(job, "packet")
        said, (entry, *rest) = packet["confined"], packet["confined"]["properties"]
        for name, edit in [
                ("a stale digest", dict(confined=dict(said, request="0" * 64))),
                ("another part", dict(confined=dict(said, properties=[dict(entry, standing=dict(selected=["live"])), *rest]))),
                ("an open property", dict(confined=dict(said, properties=[dict(entry, open=True), *rest]))),
                ("one property less", dict(confined=dict(said, properties=rest))), ("no properties", dict(confined=None)),
                ("a general strategy", dict(strategy="symbolic"))]:
            write(job, "packet", dict(packet, **edit))
            refused(f"packet, {name}", job, inputs, "evidence drift")
        write(job, "packet", packet)
        (job / "confined.json").rename(job / "kept.json")
        refused("a proof without its evidence", job, inputs, "mismatch")
        (job / "kept.json").rename(job / "confined.json")
        kept = "(.holds [⟨3, 0⟩, ⟨3, 1⟩, ⟨3, 2⟩])"
        for name, forged in [
                ("without the constraint", "ConfinedStatementV11.Claim Job.subject Job.model .Full [] none [] [] answers% "
                 f"bounds% {kept}"),
                ("the older statement", "TemporalStatementV11.Claim Job.subject Job.model .Full slots% none [] [] answers% "
                 f"{kept}")]:
            (job / "Forged.lean").write_text("import Verify\nimport TemporalStatementV11\nimport ConfinedStatementV11\n"
                                             f"example : {forged} := Job.verified\n")
            self.rejected(f"a claim, {name}", "Forged failed", check.compile_module, self.lean, self.lib, job, "Forged")
            assert "mismatch" in (job / "Forged.log").read_text().lower(), (job / "Forged.log").read_text()
        # The module that finds the proofs may not be under one.
        text = (job / "Verify.lean").read_text()
        inputs["Verify.lean"] = ("import V11ConfinedSearch\n" + text).encode()
        (job / "Verify.lean").write_bytes(inputs["Verify.lean"])
        check.compile_module(self.lean, self.lib, job, "Verify")
        refused("the search imported", job, inputs, "second reader or search under")
        inputs["Verify.lean"] = text.encode()
        (job / "Verify.lean").write_text(text)
        check.compile_module(self.lean, self.lib, job, "Verify")
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full-constrained"

        # The states are closed, and no fair behavior goes on from them. The proof for the machine without the fairness is
        # none for this one.
        unfair, inputs = self.job("unfair-within", CONFINED, "unfair_state", engine=self.exported(CONFINED, "unfair_state"))
        assert not (unfair / "confined.json").exists() and not read(unfair, "plan")["confined"], read(unfair, "plan")
        for name in ("plan", "scope", "packet", "cert"):
            data = read(job, name)
            write(unfair, name, dict(data, **({"model": "unfair_state"} if "model" in data else {})))
        write(unfair, "plan", dict(read(unfair, "plan"), within=["3.0"]))
        write(unfair, "confined", dict(good, properties={"3.0": proofs["3.0"]}, **(
            {"model": "unfair_state"} if "model" in good else {})))
        self.rejected("ways of another machine", "Verify failed", check.prove, self.lean, self.lib, unfair, inputs)
        log = (unfair / "Verify.log").read_text()
        failed = [int(n) for n in re.findall(r"Verify\.lean:(\d+):\d+: error", log)]
        lines = (unfair / "Verify.lean").read_text().splitlines()
        assert failed and lines[failed[0] - 1].startswith("theorem confined0") and "(kernel)" in log, log

        # An exit that breaks a property, and a behavior that does.
        exits = lambda tr: [("the start alone", [x for x in tr if x["a"] == [0]]),  # noqa: E731
                            ("the exit alone", [x for x in tr if x["a"] == [1]]), ("the other way", tr[::-1])]
        moved = lambda lasso: dict(lasso["states"][0], a=[1])  # noqa: E731
        stays = lambda lasso: [("the excluded state", dict(lasso, states=[moved(lasso)])),  # noqa: E731
                               ("over the exit", dict(lasso, states=[*lasso["states"], moved(lasso)]))]
        for model, route, field, edits in [("exits", "exit", "trace", exits), ("stutters", "round", "lasso", stays)]:
            job, inputs = proposed(route, model, route)
            good = read(job, route)
            for name, data in edits(good["properties"]["3.0"][field]):
                write(job, route, dict(good, properties={"3.0": {field: data}}))
                unproved(f"{route}, {name}", job)
            write(job, route, good)
            check.compile_module(self.lean, self.lib, job, "Verify")
            packet = read(job, "packet")
            said = packet["confined"]
            for name, edit in [("nothing shown", dict(confined=dict(said, **{field: None}))), ("no failure", dict(failure=None)),
                               ("another property", dict(failure=broken(3, 1))), ("another length", dict(states=7))]:
                write(job, "packet", dict(packet, **edit))
                refused(f"{route}, packet, {name}", job, inputs, "evidence drift")
            write(job, "packet", packet)
            for extra in ("cert", "confined"):
                write(job, extra, good)
                self.rejected(f"{route} beside {extra}.json", "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
                (job / f"{extra}.json").unlink()
            assert check.inspect_job(self.lean, self.lib, job, inputs)["failure"] == broken(3)

    def unsaid(self, source: str, model: str, field: str, states: list[str]) -> None:
        """The behavior that a refutation shows, by one field of its states."""
        lasso = self.run(source, model, "refuted", CONSENT)["past"]["lasso"]
        assert [s[field] for s in lasso["states"]] == states and lasso["back"] is None, lasso

    def past_receipts(self) -> None:
        """The binary withholds a receipt about the past or a deadline that was changed. It reads what each property asks
        from its own model."""
        past, claim, lasso = "result['past']", "property drift", "lasso drift"
        first = f"{past}['properties'][0]"
        finite = "a claim about the past that is not finite"
        for name, edit, why in [
                ("a general proof", "result['engine'] = 'induction'", finite),
                ("another bound", f"{first}['asks'] = dict(within=3)", claim),
                ("the past for a deadline", f"{first}['asks'] = 'past'", claim),
                ("nothing asked", f"{first}['asks'] = None", claim),
                ("an older standing", f"{first}['standing'] = 'selected'", claim),
                ("an open property", f"{first}['open'] = True", claim),
                ("one property more", f"{past}['properties'] *= 2", claim),
                ("no property", f"{past}['properties'] = []", claim),
                ("a stale digest", f"{past}['request'] = '0' * 64", "stale temporal receipt"),
                ("a behavior", f"{past}['lasso'] = dict(states=[dict(phase='Held')], back=None)", lasso),
                ("no word on the properties", f"del {past}", "swapped statement"),
                ("the older part", f"result['temporal'] = dict(request={past}['request'], properties=[])",
                 "parts that no statement has together")]:
            self.tampered(name, edit, why, LEASE, "two_changes")
        for name, edit, why in [
                ("a general refutation", "result['engine'] = 'induction'", finite),
                ("another property", "result['failure']['propertyFalse']['index'] = 1", claim),
                ("another failure", "result['failure'] = 'deadlock'", claim),
                ("another count", "result['states'] = 4", lasso), ("no behavior", f"del {past}['lasso']", lasso),
                ("a loop past the end", f"{past}['lasso']['back'] = 2", lasso),
                ("decided and omitted", "result['scope']['omitted'][:0] = [['properties', 3]]", "property scope drift"),
                ("a failure as a proof", f"del {past}['lasso'], result['failure'], result['states']; "
                 "result['status'] = 'verified-projected'", "engine disagrees: it does not find that property 0 holds")]:
            self.tampered(name, edit, why, RELEASE, "unsigned_release")
        # Credit for the two that a refutation leaves open.
        all_decided = f"[e.update(open=False) for e in {past}['properties']]"
        self.tampered("all as decided", all_decided, "property scope drift", MIXED, "fast")
        self.tampered("all as decided, and nothing open", all_decided + "; result['scope']['omitted'] = []", claim, MIXED, "fast")
        # An older property that is judged is not one of the newer ones, and none is left out of the list.
        self.tampered("the older one as past", f"{first}['asks'] = 'past'", claim, MIXED, "kept")
        self.tampered("without the older one", f"del {past}['properties'][0]", claim, MIXED, "kept")
        # The claim for the longer deadline, given to the source with the shorter one.
        good = check.check(self.sent(LEASE, "two_changes"))
        assert good["status"] == "verified-full" and recalled(good) == [2], good
        self.tampered("the claim of another deadline", f"result = dict({good!r}, receipt=result['receipt']); "
                      "result['past']['request'] = result['receipt']['request']", claim, LEASE, "one_change")

    def past_boundary(self) -> None:
        """Break the evidence about the past and deadlines, and what the packet says of it. The kernel and the audit
        refuse."""
        def write(job: Path, name: str, data: dict) -> None:
            (job / f"{name}.json").write_text(json.dumps(data, separators=(",", ":"), ensure_ascii=False))

        def read(job: Path, name: str) -> dict:
            return json.loads((job / f"{name}.json").read_text())

        def proposed(name: str, source: str, model: str, route: str, cwd: Path = ROOT) -> tuple[Path, dict]:
            job, inputs = self.job(name, source, model, cwd, engine=self.exported(source, model, cwd=cwd))
            plan = read(job, "plan")
            assert plan["past"] and not plan["temporal"] and plan["route"] == route, (name, plan)
            check.prove(self.lean, self.lib, job, inputs)
            return job, inputs

        def refused(name: str, job: Path, inputs: dict, why: str) -> None:
            self.rejected(name, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            log = (job / "Audit.log").read_text()
            assert why in log.lower(), (name, log[:2000])
            (job / "audited.json").unlink(missing_ok=True)

        def unproved(name: str, job: Path, why: str = "(kernel)") -> None:
            (job / "Verify.olean").unlink(missing_ok=True)
            self.rejected(name, "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
            assert why in (job / "Verify.log").read_text(), (name, (job / "Verify.log").read_text()[:2000])

        # Two ways lead to Queued: with a review, and without one. Only the first is in this certificate, which is the good
        # one of the model without the fast track.
        signed, _ = proposed("reviewed", RELEASE, "reviewed_release", "whole")
        fast, inputs = proposed("unsigned", RELEASE, "unsigned_release", "miss")
        assert check.inspect_job(self.lean, self.lib, fast, inputs)["failure"] == broken(3)
        merged, inputs = self.job("merged", RELEASE, "unsigned_release", engine=self.exported(RELEASE, "unsigned_release"))
        (merged / "miss.json").unlink()
        for name in ("plan", "cert", "past"):
            data = read(signed, name)
            write(merged, name, dict(data, **({"model": "unsigned_release"} if "model" in data else {})))
        packet = read(merged, "packet")
        packet["past"]["lasso"] = None
        write(merged, "packet", dict(packet, failure=None))
        self.rejected("merged histories", "Verify failed", check.prove, self.lean, self.lib, merged, inputs)
        log = (merged / "Verify.log").read_text()
        # The four states are closed. What the kernel refuses is the certificate about the past, and nothing before it.
        refused_at = [int(n) for n in re.findall(r"Verify\.lean:(\d+):\d+: error", log)]
        lines = (merged / "Verify.lean").read_text().splitlines()
        assert refused_at and all(lines[n - 1].startswith("theorem recalled0") for n in refused_at) and "(kernel)" in log, log

        # One history of a state that has two, in a model where the property holds.
        source = self.mutate("two_ways.spock", RELEASE, ("const FAST_TRACK = false;", "const FAST_TRACK = true;"),
                             ("State::published ==> once(State::reviewed)", "State::published ==> once(State::queued)"),
                             ("    fn published(self)", "    fn queued(self) -> Bool { self.stage == Queued }\n"
                              "    fn published(self)"), ("Queued => State { stage: Published }",
                              "Queued => any { State { stage: Published }, State { stage: Reviewed } }"))
        job, inputs = proposed("two-ways", source, "reviewed_release", "whole", self.home)
        good = read(job, "past")
        (at, proof), = good["properties"].items()
        histories = proof["kept"]["histories"]
        many = [i for i, (_, ms) in enumerate(histories) if len(ms) > 1]
        assert many, histories
        for keep in (0, 1):
            fewer = [[v, ms[keep:keep + 1] if i == many[0] else ms] for i, (v, ms) in enumerate(histories)]
            write(job, "past", dict(good, properties={at: dict(kept=dict(histories=fewer))}))
            unproved(f"a state with history {keep} alone", job)
        for name, kept, why in [("no state", dict(histories=[]), "(kernel)"),
                                ("without its last state", dict(histories=histories[:-1]), "(kernel)"),
                                ("a deadline for the past", dict(changes=2, left=[]), "(kernel)")]:
            write(job, "past", dict(good, properties={at: dict(kept=kept)}))
            unproved(f"histories, {name}", job, why)
        write(job, "past", dict(good, properties={"3.1": proof}))
        unproved("histories of another property", job, "error")
        write(job, "past", good)
        check.compile_module(self.lean, self.lib, job, "Verify")
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"

        # A deadline that holds: its bound, and how far each state is from the goal.
        job, inputs = proposed("deadline", LEASE, "two_changes", "whole")
        good = read(job, "past")
        kept = good["properties"]["2.0"]["kept"]
        assert kept["changes"] == 2 and [n for _, n in kept["left"]] == [2, 1, 0], kept
        for name, edit in [("another bound", dict(changes=3)), ("a state nearer than it is", dict(
                               left=[[v, max(n - 1, 0)] for v, n in kept["left"]])),
                           ("without a state on the way", dict(left=kept["left"][::2])), ("no state", dict(left=[]))]:
            write(job, "past", dict(good, properties={"2.0": dict(kept=dict(kept, **edit))}))
            unproved(f"deadline, {name}", job)
        write(job, "past", good)
        check.compile_module(self.lean, self.lib, job, "Verify")
        packet = read(job, "packet")
        said, entry = packet["past"], packet["past"]["properties"][0]
        for name, edit in [
                ("a stale digest", dict(past=dict(said, request="0" * 64))),
                ("another bound", dict(past=dict(said, properties=[dict(entry, asks=dict(within=1))]))),
                ("the past", dict(past=dict(said, properties=[dict(entry, asks="past")]))),
                ("an open property", dict(past=dict(said, properties=[dict(entry, open=True)]))),
                ("no properties", dict(past=None)),
                ("the older part", dict(past=None, temporal=dict(request=said["request"], properties=judged(True, position=2),
                                                                 lasso=None))),
                ("a general strategy", dict(strategy="symbolic"))]:
            write(job, "packet", dict(packet, **edit))
            refused(f"packet, {name}", job, inputs, "evidence drift")
        write(job, "packet", packet)
        (job / "past.json").rename(job / "kept.json")
        refused("a proof without its evidence", job, inputs, "mismatch")
        (job / "kept.json").rename(job / "past.json")
        # The proof for the other deadline of the same machine is none for this one.
        verify = (job / "Verify.olean").read_bytes()
        shorter, shorter_inputs = proposed("shorter", LEASE, "one_change", "miss")
        shutil.copyfile(shorter / "Verify.olean", job / "Verify.olean")
        refused("the refutation of another deadline", job, inputs, "mismatch")
        (job / "Verify.olean").write_bytes(verify)
        for name, claim in [
                ("another bound", "PastStatementV11.Claim Job.subject Job.model .Full [] none [] [] answers% "
                 "[(⟨2, 0⟩, .within 1)] (.holds [] [⟨2, 0⟩])"),
                ("the older statement", "TemporalStatementV11.Claim Job.subject Job.model .Full [] none [] [] answers% "
                 "(.holds [⟨2, 0⟩])")]:
            (job / "Forged.lean").write_text("import Verify\nimport TemporalStatementV11\nimport PastStatementV11\n"
                                             f"example : {claim} := Job.verified\n")
            self.rejected(f"a claim, {name}", "Forged failed", check.compile_module, self.lean, self.lib, job, "Forged")
            assert "mismatch" in (job / "Forged.log").read_text().lower(), (job / "Forged.log").read_text()
        # The module that finds the proofs may not be under one.
        text = (job / "Verify.lean").read_text()
        inputs["Verify.lean"] = ("import V11PastSearch\n" + text).encode()
        (job / "Verify.lean").write_bytes(inputs["Verify.lean"])
        check.compile_module(self.lean, self.lib, job, "Verify")
        refused("the search imported", job, inputs, "second reader or search under")
        inputs["Verify.lean"] = text.encode()
        (job / "Verify.lean").write_text(text)
        check.compile_module(self.lean, self.lib, job, "Verify")
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"

        # A deadline that fails: the behavior, the place of the request and the state past the bound.
        job, inputs = shorter, shorter_inputs
        good = read(job, "miss")
        miss = good["properties"]["2.0"]["broken"]
        states = miss["lasso"]["states"]
        for name, edit in [("another place", dict(at=0)), ("too near", dict(far=1)),
                           ("a state left out", dict(lasso=dict(miss["lasso"], states=states[:2] + states[3:]))),
                           ("no first state", dict(lasso=dict(miss["lasso"], states=states[1:])))]:
            write(job, "miss", dict(good, properties={"2.0": dict(broken=dict(miss, **edit))}))
            unproved(f"behavior, {name}", job)
        write(job, "miss", good)
        check.compile_module(self.lean, self.lib, job, "Verify")
        for extra in ("cert", "past"):
            write(job, extra, good)
            self.rejected(f"a failure beside {extra}.json", "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            (job / f"{extra}.json").unlink()
        assert check.inspect_job(self.lean, self.lib, job, inputs)["failure"] == broken(2)

        # An older property in the same claim: neither part of the evidence stands for the other.
        job, inputs = proposed("mixed", MIXED, "kept", "whole")
        older, newer = read(job, "temporal"), read(job, "past")
        assert (set(older["properties"]), set(newer["properties"])) == ({"5.0"}, {"5.1", "5.2"}), (older, newer)
        both = newer["properties"]
        write(job, "past", dict(newer, properties={"5.1": both["5.2"], "5.2": both["5.1"]}))
        unproved("the two properties change places", job)
        write(job, "past", newer)
        check.compile_module(self.lean, self.lib, job, "Verify")
        packet = read(job, "packet")
        entries = packet["past"]["properties"]
        for name, edit in [("the older one open", [dict(entries[0], open=True), *entries[1:]]),
                           ("the older one left out", entries[1:]),
                           ("the older one as past", [dict(entries[0], asks="past"), *entries[1:]])]:
            write(job, "packet", dict(packet, past=dict(packet["past"], properties=edit)))
            refused(f"mixed packet, {name}", job, inputs, "evidence drift")
        write(job, "packet", packet)
        (job / "temporal.json").rename(job / "kept.json")
        refused("mixed, without the proof of the older one", job, inputs, "mismatch")
        (job / "kept.json").rename(job / "temporal.json")
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"

        # The engine's word chooses what to attempt and is never believed.
        for name, source, model, word, found in [
                ("fails-word", RELEASE, "reviewed_release", "fails", (False, False)),
                ("holds-word", RELEASE, "unsigned_release", "holds", (True, False)),
                ("no-word", LEASE, "two_changes", "unknown", (False, False))]:
            engine = self.exported(source, model)
            job, _ = self.job(name, source, model, engine=dict(engine, temporal=dict(engine["temporal"], answers=[word])))
            plan = read(job, "plan")
            assert (plan["past"], bool(plan["recalled"])) == found, (name, plan)
        print("the engine's word gives no credit", flush=True)

    def branching(self) -> None:
        """The properties of branching time, from the binary, with nothing said of any model. Each result lists states,
        and says that it is finite."""
        run, home = self.run, self.home
        for source, model in [(ROUTES, "can_wait_forever"), (FAIR, "ordinary"), (ROUTES, "every_site_recoverable"),
                              ("spock/examples/reset_cause.spock", "same_open_reader")]:
            full = run(source, model, "verified-full")
            assert recalled(full) == ["branching"] and set(full["branching"]) == {"request", "properties"}, full
            assert full == dict(status="verified-full", engine="finite", semantics="v1.1", branching=full["branching"]), full

        # With a bound too, and beside a step property.
        both = run(CHOICES, "recoverable", "verified-full")
        assert recalled(both) == ["branching"] * 2 and "scope" not in both, both
        orders = run("spock/examples/snapshot_order.spock", "both_orders_reachable", "verified-full")
        assert recalled(orders) == ["branching"] and orders["step_properties"]["names"] == ["held_stays_put"], orders

        def fails(source: str, model: str, at: int, count: int, *asks: object, cwd: Path = ROOT) -> dict:
            """What the claim shows. It says how many states the model has, not how many are shown."""
            bad = run(source, model, "refuted", CONSENT, cwd=cwd)
            place = [isinstance(a, str) for a in asks].index(True)
            assert bad["failure"] == broken(at, place) and bad["states"] == count and recalled(bad) == list(asks), bad
            assert bad["engine"] == "finite" and not {"past", "temporal"} & bad.keys(), bad
            return bad["branching"]["failing"]

        def named(field: str, *values: str, back: int | None = None) -> dict:
            return dict(run=dict(states=[{field: v} for v in values], back=back))

        for source, model, at, count, shows in [
                (ROUTES, "recovery_not_inevitable", 2, 3, named("route", "PrimaryDown", "StandbySync", back=0)),
                (CHOICES, "may_retry_forever", 3, 4, named("phase", "Pending", "Retrying", back=0))]:
            # `expect` is no evidence, so it stays open and needs consent.
            assert run(source, model, "unverified")["reason"].startswith(CONSENT_REQUIRED)
            assert fails(source, model, at, count, "branching") == shows, (source, model)

        # Each operator where it holds and where it fails. A single run shows only that `inevitably` fails, and a path only
        # that `always_branch` does.
        for model, count in [("open_road", 9), ("no_ring", 1), ("dead_end_stays", 1), ("two_starts", 2)]:
            full = run(TOWNS, model, "verified-full")
            assert recalled(full) == ["branching"] * count and full["engine"] == "finite", full
        towns = lambda *names: [dict(place=n) for n in names]  # noqa: E731
        [home_, town] = towns("Home", "Town")
        for model, count, shows in [
                ("not_possible", 4, dict(start=home_)), ("not_always", 4, dict(path=towns("Home", "Road", "Town"))),
                ("not_inevitable", 4, named("place", "Home", "Ring", back=0)), ("not_next", 4, dict(start=home_)),
                ("not_both", 4, dict(start=home_)), ("no_way_to_stay", 3, dict(start=home_)),
                ("dead_end", 2, named("place", "Home", "Road")), ("one_start_fails", 3, dict(start=town)),
                ("no_other_town", 3, dict(start=home_))]:
            assert fails(TOWNS, model, 5, count, "branching") == shows, model

        # One operator inside another. The path ends, and the run stays, where the inner formula is false.
        full = run(INNER, "nested", "verified-full")
        assert recalled(full) == ["branching"] * 8 and full["engine"] == "finite", full
        for model, shows in [
                ("no_way_back", dict(path=towns("Home", "Road"))), ("not_every_way", dict(path=[home_])),
                ("not_in_the_end", named("place", "Home", "Ring", back=0)), ("not_after_two", dict(start=home_))]:
            assert fails(INNER, model, 2, 4, "branching") == shows, model
        pending = dict(path=[dict(phase="Pending")])
        assert fails(CHOICES, "no_rollback", 3, 3, "branching", ("branching", "open")) == pending

        # Within a bound. A path shows as many changes as it has, unless the run comes back or ends before that.
        full = run(BOUNDS, "bounded", "verified-full")
        assert recalled(full) == ["branching"] * 8 and full["engine"] == "finite", full
        assert recalled(run(BOUNDS, "straight", "verified-full")) == ["branching"]
        for model, count, shows in [
                ("too_soon", 4, dict(start=home_)), ("not_away_for_two", 4, dict(path=towns("Home", "Road", "Town"))),
                ("round_for_five", 4, named("place", "Home", "Ring", back=0)),
                ("too_slow", 3, dict(path=towns("Home", "Road"))),
                ("ends_in_town", 3, named("place", "Home", "Road", "Town"))]:
            assert fails(BOUNDS, model, 3, count, "branching") == shows, model
        # The front end lowers a deadline to the same formula as this one. The reader of deadlines knows only `leads_to`.
        hurry = "within(1) { possibly(State::settled) }"
        for name, form, asks in [
                ("written_out", "always_branch(State::retrying ==> within(1) { inevitably(State::pending) })", "branching"),
                ("deadline", "within(1) { leads_to(State::retrying, State::pending) }", 1)]:
            due = run(self.mutate(f"{name}.spock", CHOICES, (hurry, form), (
                "    fn settled(self)", "    fn retrying(self) -> Bool { self.phase == Retrying }\n    fn settled(self)")),
                "recoverable", "verified-full", cwd=home)
            assert recalled(due) == ["branching", asks], due

        # One change to the source, under another name, and the answer is another one.
        back = "StandbySync => any { State { route: PrimaryDown }, State { route: Serving } },"
        only, stay = "StandbySync => State { route: Serving },", "potentially_always(State::offline)"
        split, park = "0 => any { self.move_to(1), self.move_to(2) },", "{ possibly(State::parked) }"
        for name, source, model, edits, status in [
                ("no_way_back", ROUTES, "recovery_not_inevitable", [(back, only)], "verified-projected"),
                ("no_wait", ROUTES, "can_wait_forever", [(back, only)], "refuted"),
                ("every_state", ROUTES, "can_wait_forever", [(stay, stay.replace("potentially_always", "always_branch"))],
                 "refuted"),
                ("no_way_out", ROUTES, "every_site_recoverable", [(back, "StandbySync => self,")], "refuted"),
                ("closed_way", FAIR, "ordinary", [(split, "0 => self.move_to(2),")], "refuted"),
                ("next_one", FAIR, "ordinary", [(park, park.replace("possibly", "possibly_next"))], "verified-full"),
                ("opposite", FAIR, "ordinary", [(park, park.replace("possibly", "!possibly"))], "refuted")]:
            found = run(self.mutate(f"{name}.spock", source, *edits), model, status, CONSENT, cwd=home)
            assert recalled(found) == ["branching"] and found["engine"] == "finite", found

        # Properties of the older kinds in the same model. One of branching time that fails leaves them open.
        full = run(BESIDE, "all_three", "verified-full")
        assert recalled(full) == ["older", "past", "branching"] and not {"past", "temporal"} & full.keys(), full
        fails(BESIDE, "last_fails", 3, 4, ("older", "open"), "branching")
        partly = run(BESIDE, "one_open", "verified-projected", CONSENT)
        assert recalled(partly) == ["older", "branching", ("older", "open")], partly
        # An older one fails. The claim is an older one, and leaves that of branching time open.
        for name, old, new, block in [
                ("leaves", "Granted => self,", "Granted => State { step: Asked },", "temporal"),
                ("unchecked", "init() -> State { State { step: Asked } }", "init() -> State { State { step: Granted } }", "past")]:
            first = run(self.mutate(f"{name}.spock", BESIDE, (old, new)), "all_three", "refuted", CONSENT, cwd=home)
            assert "branching" not in first and first[block]["properties"][2]["open"], first

        # With no clauses a fair path still needs a witness. Nested requests stay open.
        for name, form in [("fair", "possibly_fair(State::parked)"), ("bounded_fair", "within(1) { possibly_fair(State::parked) }"),
                           ("inner_fair", "possibly(possibly_fair(State::parked))")]:
            source = self.mutate(f"{name}_way.spock", FAIR, (park, "{ " + form + " }"))
            if name != "inner_fair":
                reach = run(source, "ordinary", "verified-full", cwd=home)
                assert reach["fair_reach"]["strong"] == [], reach
                continue
            left = run(source, "ordinary", "verified-projected", CONSENT, cwd=home)
            assert not {"branching", "past", "temporal"} & left.keys(), left
            assert [k for k, _ in left["scope"]["omitted"]] == ["properties"], left

    def branching_receipts(self) -> None:
        """The binary withholds a receipt about branching time that was changed. It reads what each property asks from its
        own model."""
        said, claim, shown = "result['branching']", "property drift", "failure drift"
        first, state = f"{said}['properties'][0]", "dict(route='PrimaryDown')"
        finite = "a claim about branching time that is not finite"
        for name, edit, why in [
                ("a general proof", "result['engine'] = 'induction'", finite),
                ("the past", f"{first}['asks'] = 'past'", claim),
                ("a deadline", f"{first}['asks'] = dict(within=1)", claim),
                ("nothing asked", f"{first}['asks'] = None", claim),
                ("an older standing", f"{first}['standing'] = 'selected'", claim),
                ("an open property", f"{first}['open'] = True", claim),
                ("one property more", f"{said}['properties'] *= 2", claim),
                ("no property", f"{said}['properties'] = []", claim),
                ("a stale digest", f"{said}['request'] = '0' * 64", "stale temporal receipt"),
                ("a failure", f"{said}['failing'] = dict(start={state})", shown),
                ("no word on the properties", f"del {said}", "swapped statement"),
                ("the part of the past", f"result['past'] = dict(request={said}['request'], properties=[])",
                 "parts that no statement has together")]:
            self.tampered(f"branching, {name}", edit, why, ROUTES, "can_wait_forever")
        for name, edit, why in [
                ("a general refutation", "result['engine'] = 'induction'", finite),
                ("another property", "result['failure']['propertyFalse']['index'] = 1", claim),
                ("another failure", "result['failure'] = 'deadlock'", claim),
                ("no run", f"del {said}['failing']", shown),
                ("a path for a run", f"{said}['failing'] = dict(path=[{state}])", shown),
                ("a loop past the end", f"{said}['failing']['run']['back'] = 1", shown),
                ("decided and omitted", "result['scope']['omitted'][:0] = [['properties', 2]]", "property scope drift"),
                ("a failure as a proof", f"del {said}['failing'], result['failure'], result['states']; "
                 "result['status'] = 'verified-projected'", "engine disagrees: it does not find that property 0 holds")]:
            self.tampered(f"branching, {name}", edit, why, ROUTES, "recovery_not_inevitable")
        # Credit for the one that a refutation leaves open, and for the one that has no meaning.
        decided = f"[e.update(open=False) for e in {said}['properties']]"
        self.tampered("branching, all as decided", decided, "property scope drift", BESIDE, "last_fails")
        self.tampered("branching, the fair one", decided + "; del result['scope']; result['status'] = 'verified-full'", claim,
                       BESIDE, "one_open")
        self.tampered("branching, without the older one", f"del {said}['properties'][0]", claim, BESIDE, "all_three")
        self.tampered("branching as the past", f"result['past'] = result.pop('branching'); "
                      "result['receipt']['statement'] = 'PastStatementV11.Claim'", claim, BESIDE, "all_three")

    def branching_boundary(self) -> None:
        """Break the evidence about branching time, and what the packet says of it. The kernel and the audit refuse."""
        def write(job: Path, name: str, data: dict) -> None:
            (job / f"{name}.json").write_text(json.dumps(data, separators=(",", ":"), ensure_ascii=False))

        def read(job: Path, name: str) -> dict:
            return json.loads((job / f"{name}.json").read_text())

        def proposed(name: str, source: str, model: str) -> tuple[Path, dict]:
            job, inputs = self.job(name, source, model, engine=self.exported(source, model))
            plan = read(job, "plan")
            assert plan["branching"] and not (plan["past"] or plan["temporal"]) and plan["route"] == "whole", (name, plan)
            check.prove(self.lean, self.lib, job, inputs)
            return job, inputs

        def refused(name: str, job: Path, inputs: dict, why: str) -> None:
            self.rejected(name, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            log = (job / "Audit.log").read_text()
            assert why in log.lower(), (name, log[:2000])
            (job / "audited.json").unlink(missing_ok=True)

        def unproved(name: str, job: Path, why: str = "(kernel)") -> None:
            (job / "Verify.olean").unlink(missing_ok=True)
            self.rejected(name, "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
            assert why in (job / "Verify.log").read_text(), (name, (job / "Verify.log").read_text()[:2000])

        def whole(job: Path, inputs: dict) -> dict:
            check.compile_module(self.lean, self.lib, job, "Verify")
            return check.inspect_job(self.lean, self.lib, job, inputs)

        # One that holds. Service has a number, and the two states that can wait forever have none.
        job, inputs = proposed("waits", ROUTES, "can_wait_forever")
        good = read(job, "branch")
        marks = good["properties"]["2.0"]["marks"]
        ranks = marks["ranks"]
        assert len(ranks) == 1, ranks
        states = read(job, "cert")["states"]
        for name, edit in [("no numbers", []), ("a number too many", [[s, i] for i, s in enumerate(states)])]:
            write(job, "branch", dict(good, properties={"2.0": dict(marks=dict(marks, ranks=edit))}))
            unproved(f"numbers, {name}", job)
        write(job, "branch", dict(good, properties={"2.1": dict(marks=marks)}))
        unproved("the numbers of another property", job, "error")
        write(job, "branch", dict(good, properties={}))
        unproved("no property", job, "error")
        write(job, "branch", good)
        assert whole(job, inputs)["status"] == "verified-full"
        packet = read(job, "packet")
        said, entry = packet["branching"], packet["branching"]["properties"][0]
        for name, edit in [
                ("a stale digest", dict(branching=dict(said, request="0" * 64))),
                ("the past", dict(branching=dict(said, properties=[dict(entry, asks="past")]))),
                ("nothing asked", dict(branching=dict(said, properties=[dict(entry, asks=None)]))),
                ("an open property", dict(branching=dict(said, properties=[dict(entry, open=True)]))),
                ("no properties", dict(branching=None)),
                ("a failure", dict(branching=dict(said, failing=dict(start=dict(route="Serving"))))),
                ("the part of the past", dict(branching=None, past=dict(request=said["request"], properties=[
                    dict(entry, asks="past")], lasso=None))),
                ("a general strategy", dict(strategy="symbolic"))]:
            write(job, "packet", dict(packet, **edit))
            refused(f"branching packet, {name}", job, inputs, "evidence drift")
        write(job, "packet", packet)
        (job / "branch.json").rename(job / "kept.json")
        refused("branching, a proof without its evidence", job, inputs, "mismatch")
        (job / "kept.json").rename(job / "branch.json")

        # One that fails in the same graph: its numbers, its run, and what the packet says.
        lost, lost_inputs = proposed("retries", ROUTES, "recovery_not_inevitable")
        found = check.inspect_job(self.lean, self.lib, lost, lost_inputs)
        assert (found["status"], found["failure"], found["states"]) == ("refuted", broken(2), 3), found
        verify = (job / "Verify.olean").read_bytes()
        shutil.copyfile(lost / "Verify.olean", job / "Verify.olean")
        refused("the refutation of another property", job, inputs, "mismatch")
        (job / "Verify.olean").write_bytes(verify)
        good = read(lost, "branch")
        entry = good["properties"]["2.0"]
        loop = entry["failing"]["run"]
        [start, away] = loop["states"]
        serving = [s for s in states if s not in (start, away)]
        for name, edit in [
                ("a start for a run", dict(start=away)), ("a path for a run", dict(path=[start])),
                ("another first state", dict(run=dict(loop, states=[away, start]))),
                ("a run through the goal", dict(run=dict(loop, states=[start, *serving]))),
                ("a run that waits", dict(run=dict(loop, states=[start], back=None)))]:
            write(lost, "branch", dict(good, properties={"2.0": dict(entry, failing=edit)}))
            unproved(f"failure, {name}", lost)
        write(lost, "branch", dict(good, properties={"2.0": dict(entry, marks=dict(entry["marks"], ranks=[[s, 0] for s in states]))}))
        unproved("failure, numbers for every state", lost)
        write(lost, "branch", dict(good, properties={"2.0": dict(marks=entry["marks"])}))
        unproved("failure, as a proof", lost, "error")
        write(lost, "branch", good)
        assert whole(lost, lost_inputs)["failure"] == broken(2)
        packet = read(lost, "packet")
        for name, edit in [("no failure", dict(failure=None)), ("another count", dict(states=2)),
                           ("another property", dict(failure=broken(2, 1))),
                           ("no run", dict(branching=dict(packet["branching"], failing=None)))]:
            write(lost, "packet", dict(packet, **edit))
            refused(f"failure packet, {name}", lost, lost_inputs, "evidence drift")
        write(lost, "packet", packet)
        assert check.inspect_job(self.lean, self.lib, lost, lost_inputs)["failure"] == broken(2)

        for name, claim in [
                ("the older statement", "TemporalStatementV11.Claim Job.subject Job.model .Full [] none [] [] answers% "
                 "(.holds [⟨2, 0⟩])"),
                ("the past", "PastStatementV11.Claim Job.subject Job.model .Full [] none [] [] answers% [] (.holds [] [⟨2, 0⟩])"),
                ("one more", "BranchStatementV11.Claim Job.subject Job.model .Full [] none [] [] answers% [] [⟨2, 0⟩, ⟨2, 1⟩] "
                 "(.holds [] [] [⟨2, 0⟩, ⟨2, 1⟩])")]:
            (job / "Forged.lean").write_text("import Verify\nimport BranchStatementV11\n"
                                             f"example : {claim} := Job.verified\n")
            self.rejected(f"a claim, {name}", "Forged failed", check.compile_module, self.lean, self.lib, job, "Forged")
            assert "mismatch" in (job / "Forged.log").read_text().lower(), (job / "Forged.log").read_text()
        # The modules that find and name the evidence may not be under a proof.
        text = (job / "Verify.lean").read_text()
        for module in ("V11BranchSearch", "V11BranchWitness"):
            inputs["Verify.lean"] = (f"import {module}\n" + text).encode()
            (job / "Verify.lean").write_bytes(inputs["Verify.lean"])
            check.compile_module(self.lean, self.lib, job, "Verify")
            refused(f"{module} imported", job, inputs, "second reader or search under")
        inputs["Verify.lean"] = text.encode()
        (job / "Verify.lean").write_text(text)
        assert whole(job, inputs)["status"] == "verified-full"

        # The three kinds in one claim: no part of the evidence stands for another.
        job, inputs = proposed("three", BESIDE, "all_three")
        parts = {name: read(job, name) for name in ("temporal", "past", "branch")}
        keys = [set(part["properties"]) for part in parts.values()]
        assert [len(k) for k in keys] == [1, 1, 1] and len(set.union(*keys)) == 3, keys
        for name in ("temporal", "past"):
            (job / f"{name}.json").rename(job / "kept.json")
            refused(f"three kinds, without {name}", job, inputs, "mismatch")
            (job / "kept.json").rename(job / f"{name}.json")
        packet = read(job, "packet")
        entries = packet["branching"]["properties"]
        for name, edit in [("the older one open", [dict(entries[0], open=True), *entries[1:]]),
                           ("the older one left out", entries[1:]),
                           ("the past as branching time", [entries[0], dict(entries[1], asks="branching"), entries[2]])]:
            write(job, "packet", dict(packet, branching=dict(packet["branching"], properties=edit)))
            refused(f"three kinds, {name}", job, inputs, "evidence drift")
        write(job, "packet", packet)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"

        # The engine's word chooses what to attempt and is never believed.
        for name, model, word, found in [
                ("fails-of-true", "can_wait_forever", "fails", (False, False)),
                ("holds-of-false", "recovery_not_inevitable", "holds", (True, True)),
                ("no-word-of-it", "can_wait_forever", "unknown", (False, False))]:
            engine = self.exported(ROUTES, model)
            job, _ = self.job(name, ROUTES, model, engine=dict(engine, temporal=dict(engine["temporal"], answers=[word])))
            plan = read(job, "plan")
            assert (plan["branching"], plan["forked"]) == found, (name, plan)
        print("the engine's word on branching time gives no credit", flush=True)

    def loop_steps(self) -> None:
        """A fair stutter can be repeated. It cannot jump back to the initial state."""
        source = self.mutate("visits.spock", PRISONER, ("eventually(fn(s: State) { s.announced })",
                             "all p: Prisoner { always(eventually(fn(s: State) { p in s.has_visited })) }"))
        job, inputs = self.job("long-loop", source, "three", self.home,
                               engine=self.exported(source, "three", cwd=self.home))
        path = job / "temporal.json"
        temporal = json.loads(path.read_bytes())
        ways = temporal["properties"]["5.0"]["proof"]["ways"]
        loop = ways[-1][1]
        assert len(loop["states"]) == 1
        loop["states"] *= 2 * check.LOOP_STEPS + 1
        loop["back"] = 0
        path.write_text(json.dumps(temporal))
        # The mutation happened after planning. Exercise the long-loop split
        # with the new estimate, then corrupt the last step at the same size.
        plan = json.loads((job / "plan.json").read_bytes())
        plan["loopSizes"].append([len(ways) - 1, len(loop["states"])])
        (job / "plan.json").write_text(json.dumps(plan))
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        loop["states"][-1] = ways[0][0]
        path.write_text(json.dumps(temporal))
        (job / "Verify.olean").unlink()
        try:
            check.prove(self.lean, self.lib, job, inputs)
        except check.Refusal as error:
            failed = str(error).removesuffix(" failed")
            assert failed.startswith("Part") and "(kernel)" in (job / f"{failed}.log").read_text(), failed
            print("invalid last loop step rejected:", error, flush=True)
        else:
            raise AssertionError("invalid last loop step accepted")
        assert not (job / "Verify.olean").exists()

    def temporal_suffixes(self) -> None:
        """A large product can fit when its outer always is checked at every reachable state."""
        for source, model, position, count in [
                ("spock/specs/sync_termination_detection.spock", "seven", 7, 2),
                ("spock/specs/ewd840.spock", "ring_of_3", 7, 1)]:
            found = self.run(source, model, "verified-full", room=())
            assert found["temporal"]["properties"] == judged(*([True] * count), position=position), found
            if "refinements" in found:
                assert all(not r["open"] for r in found["refinements"]), found

    def chances(self) -> None:
        """The properties about chances, from the binary, with nothing said of any model. Each result lists the states, and is
        about all positive weights."""
        run = self.run
        surely, always, somehow = "almost-surely", "positively-all", "positively-exists"
        for source, model, asks in [(COIN, "fair_coin", [surely]), (RETRYING, "retry", [surely, always]),
                                    (PACKED, "packed", [surely]), (DRAWS, "one_draw", [surely, always, somehow]),
                                    (DRAWS, "turns", [surely, always, somehow]), (DRAWS, "nothing_to_draw", [surely, always, somehow]),
                                    (DRAWS, "already_there", [surely, always, somehow])]:
            full = run(source, model, "verified-full")
            assert recalled(full) == asks and set(full["chances"]) == {"request", "properties"}, full
            assert full == dict(status="verified-full", engine="finite", semantics="v1.1", chances=full["chances"]), full

        # One that fails leaves the others open, also one that holds. The start shows it, and the count is of all states.
        for source, model, at, count, asks, start in [
                (COIN, "scheduler_can_refuse", 3, 2, [surely], dict(delivered=False)),
                (RETRYING, "may_park", 4, 2, [(somehow, "open"), always], dict(status="Waiting")),
                (RETRYING, "may_lose", 4, 3, [(always, "open"), surely], dict(status="Waiting"))]:
            # `expect` is no evidence, so it stays open and needs consent.
            assert run(source, model, "unverified")["reason"].startswith(CONSENT_REQUIRED)
            bad = run(source, model, "refuted", CONSENT)
            assert bad["failure"] == broken(at, len(asks) - 1) and bad["states"] == count and recalled(bad) == asks, bad
            assert bad["engine"] == "finite" and bad["chances"]["failing"] == dict(start=start), bad
            assert ["properties", at] in bad["scope"]["omitted"] or len(asks) == 1, bad
        # Written for the reader of the language, in the old form of a closure. As it is it stops at 3, which refutes it before any
        # question. Without that check 4 is a trap: two draws of a face can miss 3.
        old, new, ask = "|s: State| s.value >= 2", "fn(s: State) { s.value >= 2 }", "properties = [State::as_"
        case = "tools/surface/cases/case0011.spock"
        stops = run(self.mutate("stops.spock", case, (old, new)), "sample", "refuted", CONSENT, cwd=self.home)
        assert stops["failure"] == "deadlock" and "chances" not in stops, stops
        assert ["properties", 2] in stops["scope"]["omitted"], stops
        faces = self.mutate("faces.spock", case, (old, new), (ask, "deadlock = false; " + ask))
        bad = run(faces, "sample", "refuted", CONSENT, cwd=self.home)
        assert recalled(bad) == [surely, (always, "open"), (somehow, "open")] and bad["states"] == 5, bad
        assert bad["chances"]["failing"] == dict(start=dict(value=0)), bad
        # Two arms in place of one draw, a trap, and one of two starts.
        for model in ("two_arms_surely", "two_arms_all", "may_trap_surely", "one_bad_start", "never_there"):
            assert set(run(DRAWS, model, "refuted", CONSENT)["chances"]["failing"]) == {"start"}, model
        assert recalled(run(DRAWS, "two_arms_some", "verified-full")) == [somehow]

        # A change of the source changes the verdict: the draw becomes a choice of the scheduler, which may refuse forever.
        name = self.mutate("no_loss.spock", RETRYING, ("const CAN_LOSE = true;", "const CAN_LOSE = false;"))
        assert recalled(run(name, "may_lose", "verified-projected", CONSENT, cwd=self.home)) == [always, surely]

        # A closure by slot. Its proof goes through the other theorem about the reachable states.
        self.place("ladder.spock", LADDER)
        assert recalled(run("ladder.spock", "climbs", "verified-full", cwd=self.home)) == [surely, somehow]
        stays = run("ladder.spock", "stays", "refuted", CONSENT, cwd=self.home)
        assert recalled(stays) == [(somehow, "open"), surely] and stays["states"] == 41, stays

        # The engine refuses these models, so there is no request to Lean and no verdict.
        for model in ("picks", "nothing_random", "draws_at_the_start", "mixed_kinds", "constrained", "fair"):
            proc = subprocess.run([self.binary, "check", UNREAD, "--model", model, "--experimental-source-certificate", *ROOM, CONSENT],
                                  cwd=ROOT, capture_output=True, text=True, timeout=600)
            assert proc.returncode not in (0, 1) and not any(f'"{claim}"' in proc.stdout for claim in CLAIMS), (model, proc)

    def chances_receipts(self) -> None:
        """The binary withholds a receipt about chances that was changed. It reads each question from its own model."""
        said, claim, shown = "result['chances']", "property drift", "failure drift"
        entry = f"{said}['properties'][0]"
        for name, edit, why in [
                ("a stale digest", f"{said}['request'] = '0' * 64", "stale temporal receipt"),
                ("a general engine", "result['engine'] = 'induction'", "a claim about chances that is not finite"),
                ("no entries", f"{said}['properties'] = []", claim),
                ("another question", f"{entry}['asks'] = 'positively-exists'", claim),
                ("branching time", f"{entry}['asks'] = 'branching'", claim),
                ("no question", f"{entry}['asks'] = None", claim),
                ("one of the oldest reader", f"{entry}['standing'] = 'selected'", claim),
                ("another place", f"{entry}['index'] = 1", claim),
                ("one left out", f"del {said}['properties'][1]", claim),
                ("a hidden omission", f"{entry}['open'] = True", "property scope drift"),
                ("a start beside a proof", f"{said}['failing'] = dict(start={{}})", shown),
                ("as branching time", "result['branching'] = result.pop('chances'); "
                 "result['receipt']['statement'] = 'BranchStatementV11.Claim'", claim)]:
            self.tampered(f"chances, {name}", edit, why, RETRYING, "retry")
        for name, edit, why in [
                ("no start", f"del {said}['failing']", shown),
                ("a path for a start", f"{said}['failing'] = dict(path=[{said}['failing']['start']])", shown),
                ("another property", "result['failure']['propertyFalse']['index'] = 0", claim),
                # The other one holds, and this claim says nothing of it.
                ("credit for the open one", f"{entry}['open'] = False", "property scope drift"),
                ("credit for it in the scope as well",
                 f"{entry}['open'] = False; result['scope']['omitted'].remove(['properties', 4])", claim),
                ("a failure as a proof", f"del {said}['failing'], result['failure'], result['states']; "
                 "result['status'] = 'verified-projected'", "engine disagrees: it does not find that property 1 holds")]:
            self.tampered(f"unlikely, {name}", edit, why, RETRYING, "may_park")

    def chances_boundary(self) -> None:
        """Break the evidence about chances, and what the packet says of it. The kernel and the audit refuse."""
        def write(job: Path, name: str, data: dict) -> None:
            (job / f"{name}.json").write_text(json.dumps(data, separators=(",", ":"), ensure_ascii=False))

        def read(job: Path, name: str) -> dict:
            return json.loads((job / f"{name}.json").read_text())

        def proposed(name: str, source: str, model: str) -> tuple[Path, dict]:
            job, inputs = self.job(name, source, model, engine=self.exported(source, model))
            plan = read(job, "plan")
            assert plan["chances"] and not any(plan[k] for k in ("branching", "past", "temporal")), (name, plan)
            assert plan["route"] == "whole", (name, plan)
            check.prove(self.lean, self.lib, job, inputs)
            return job, inputs

        def refused(name: str, job: Path, inputs: dict, why: str) -> None:
            self.rejected(name, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            log = (job / "Audit.log").read_text()
            assert why in log.lower(), (name, log[:2000])
            (job / "audited.json").unlink(missing_ok=True)

        def unproved(name: str, job: Path, why: str = "(kernel)") -> None:
            (job / "Verify.olean").unlink(missing_ok=True)
            self.rejected(name, "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
            assert why in (job / "Verify.log").read_text(), (name, (job / "Verify.log").read_text()[:2000])

        def whole(job: Path, inputs: dict) -> dict:
            check.compile_module(self.lean, self.lib, job, "Verify")
            return check.inspect_job(self.lean, self.lib, job, inputs)

        # One that holds: a number for each state, and no way to a state without one.
        job, inputs = proposed("coin", COIN, "fair_coin")
        good = read(job, "odds")
        odds = good["properties"]["3.0"]["odds"]
        assert len(odds["draws"]) == 2 and not odds["leads"], odds
        states = read(job, "cert")["states"]
        for name, edit in [("no numbers", dict(odds, draws=[])), ("equal numbers", dict(odds, draws=[[s, 0] for s in states])),
                           ("a trap", dict(odds, leads=[[s, i] for i, s in enumerate(states)]))]:
            write(job, "odds", dict(good, properties={"3.0": dict(odds=edit)}))
            unproved(f"odds, {name}", job)
        write(job, "odds", dict(good, properties={"3.1": dict(odds=odds)}))
        unproved("odds of another property", job, "error")
        write(job, "odds", dict(good, properties={}))
        unproved("odds of no property", job, "error")
        write(job, "odds", good)
        assert whole(job, inputs)["status"] == "verified-full"
        packet = read(job, "packet")
        said, entry = packet["chances"], packet["chances"]["properties"][0]
        for name, edit in [
                ("a stale digest", dict(chances=dict(said, request="0" * 64))),
                ("another question", dict(chances=dict(said, properties=[dict(entry, asks="positively-all")]))),
                ("nothing asked", dict(chances=dict(said, properties=[dict(entry, asks=None)]))),
                ("an open property", dict(chances=dict(said, properties=[dict(entry, open=True)]))),
                ("no properties", dict(chances=None)),
                ("a failure", dict(chances=dict(said, failing=dict(start=dict(delivered=False))))),
                ("the part of branching time", dict(chances=None, branching=dict(said, properties=[dict(entry, asks="branching")]))),
                ("a general strategy", dict(strategy="symbolic"))]:
            write(job, "packet", dict(packet, **edit))
            refused(f"chances packet, {name}", job, inputs, "evidence drift")
        write(job, "packet", packet)
        (job / "odds.json").rename(job / "kept.json")
        refused("chances, a proof without its evidence", job, inputs, "mismatch")
        (job / "kept.json").rename(job / "odds.json")
        # Evidence about another kind has no place beside it.
        write(job, "branch", dict(good, properties={}))
        refused("chances, beside branching time", job, inputs, "a proof without a property")
        (job / "branch.json").unlink()

        # One that fails in the same source: its numbers, its start, and what the packet says.
        lost, lost_inputs = proposed("refuses", COIN, "scheduler_can_refuse")
        found = check.inspect_job(self.lean, self.lib, lost, lost_inputs)
        assert (found["status"], found["failure"], found["states"]) == ("refuted", broken(3), 2), found
        verify = (job / "Verify.olean").read_bytes()
        shutil.copyfile(lost / "Verify.olean", job / "Verify.olean")
        refused("the refutation of another model", job, inputs, "mismatch")
        (job / "Verify.olean").write_bytes(verify)
        good = read(lost, "odds")
        entry = good["properties"]["3.0"]
        [away] = [s for s in read(lost, "cert")["states"] if s != entry["start"]]
        for name, edit in [("another start", dict(entry, start=away)),
                           ("no way to the trap", dict(entry, odds=dict(entry["odds"], leads=[]))),
                           ("the numbers of a fair coin", dict(entry, odds=odds))]:
            write(lost, "odds", dict(good, properties={"3.0": edit}))
            unproved(f"unlikely, {name}", lost)
        write(lost, "odds", dict(good, properties={"3.0": dict(odds=entry["odds"])}))
        unproved("unlikely, as a proof", lost, "error")
        write(lost, "odds", good)
        assert whole(lost, lost_inputs)["failure"] == broken(3)
        packet = read(lost, "packet")
        for name, edit in [("no failure", dict(failure=None)), ("another count", dict(states=1)),
                           ("another property", dict(failure=broken(3, 1))),
                           ("no start", dict(chances=dict(packet["chances"], failing=None)))]:
            write(lost, "packet", dict(packet, **edit))
            refused(f"unlikely packet, {name}", lost, lost_inputs, "evidence drift")
        write(lost, "packet", packet)
        assert check.inspect_job(self.lean, self.lib, lost, lost_inputs)["failure"] == broken(3)

        for name, claim in [
                ("branching time", "BranchStatementV11.Claim Job.subject Job.model .Full [] none [] [] answers% [] [⟨3, 0⟩] "
                 "(.holds [] [] [⟨3, 0⟩])"),
                ("one more", "ProbStatementV11.Claim Job.subject Job.model .Full [] none [] [] answers% [] [] [⟨3, 0⟩, ⟨3, 1⟩] "
                 "(.holds [⟨3, 0⟩, ⟨3, 1⟩])")]:
            (job / "Forged.lean").write_text("import Verify\nimport ProbStatementV11\n"
                                             f"example : {claim} := Job.verified\n")
            self.rejected(f"a claim about chances, {name}", "Forged failed", check.compile_module, self.lean, self.lib, job, "Forged")
            assert "mismatch" in (job / "Forged.log").read_text().lower(), (job / "Forged.log").read_text()
        # The module that finds the numbers may not be under a proof.
        text = (job / "Verify.lean").read_text()
        inputs["Verify.lean"] = ("import V11ProbSearch\n" + text).encode()
        (job / "Verify.lean").write_bytes(inputs["Verify.lean"])
        check.compile_module(self.lean, self.lib, job, "Verify")
        refused("V11ProbSearch imported", job, inputs, "second reader or search under")
        inputs["Verify.lean"] = text.encode()
        (job / "Verify.lean").write_text(text)
        assert whole(job, inputs)["status"] == "verified-full"

        # The engine's word chooses what to attempt and is never believed.
        for name, model, word, found in [
                ("fails-of-sure", "fair_coin", "fails", (False, False)),
                ("holds-of-unsure", "scheduler_can_refuse", "holds", (True, True)),
                ("no-word-of-chances", "fair_coin", "unknown", (False, False))]:
            engine = self.exported(COIN, model)
            job, _ = self.job(name, COIN, model, engine=dict(engine, temporal=dict(engine["temporal"], answers=[word])))
            plan = read(job, "plan")
            assert (plan["chances"], plan["unlikely"]) == found, (name, plan)
        print("the engine's word on chances gives no credit", flush=True)

    def temporal_slices(self) -> None:
        """A closure by slot. The proof of the property is a module of its own, and none may be left out."""
        # An unsplit slot proof still needs the singleton states for listed steps.
        self.place("listed.spock", """
struct State { credit: Int }
impl State {
    action init() -> State { State { credit: 0 } }
    action next(self) -> State { Self { ..self, credit: if self.credit < 34 { self.credit + 1 } else { 34 } } }
    fn ok(self) -> Bool { self.credit <= 34 }
    fn mono(self, next: State) -> Bool { next.credit >= self.credit }
    fn stays_ok() -> Temporal { always(State::ok) }
}
model counter {
    init = State::init;
    next = State::next;
    invariants = [State::ok];
    step_properties = [State::mono];
    properties = [State::stays_ok];
    deadlock = false;
}
""")
        engine = self.exported("listed.spock", "counter", cwd=self.home)
        job, inputs = self.job("listed", "listed.spock", "counter", self.home, engine=engine)
        plan = json.loads((job / "plan.json").read_text())
        assert plan["route"] == "slots" and plan["listedSteps"] and plan["holding"] == ["4.0"], plan
        (job / "plan.json").write_text(json.dumps(dict(plan, depth=0)))
        check.prove(self.lean, self.lib, job, inputs)
        said = check.inspect_job(self.lean, self.lib, job, inputs)
        assert said["status"] == "verified-full" and said["temporal"]["properties"] == judged(True, position=4), said
        self.run("listed.spock", "counter", "verified-full", cwd=self.home, room=())

        source, model = "spock/specs/cat.spock", "even_boxes"
        job, inputs = self.job("temporal-slices", source, model, engine=self.exported(source, model))
        plan = json.loads((job / "plan.json").read_text())
        assert plan["route"] == "slots" and plan["holding"] == ["4.0"] and plan["states"] == 48, plan
        (job / "plan.json").write_text(json.dumps(dict(plan, depth=2)))
        check.prove(self.lean, self.lib, job, inputs)
        said = check.inspect_job(self.lean, self.lib, job, inputs)
        assert said["status"] == "verified-full" and said["temporal"]["properties"] == judged(True, position=4), said
        (job / "audited.json").unlink()
        # Every position is a start. Include the boundary between two groups.
        temporal = json.loads((job / "temporal.json").read_bytes())
        proof = temporal["properties"]["4.0"]["proof"]
        nodes = proof["nodes"]
        mid = len(nodes) // 2
        for side, kept in [("first", nodes[1:]), ("middle", nodes[:mid] + nodes[mid + 1:]), ("last", nodes[:-1])]:
            proof["nodes"] = kept
            (job / "missing.json").write_text(json.dumps(temporal))
            self.recompiled(f"product missing its {side} start", job, "Product0Data",
                            '"temporal.json"', '"missing.json"', "mismatch")
        self.recompiled("a closure without its property", job, "Verify", "import Product0\n", "", "both_")
        self.recompiled("a property without its ways", job, "Verify", "checks 0 kernel_rfl% both_",
                        "checks 1 kernel_rfl% both_", "mismatch")
        self.recompiled("a product missing a closure slice", job, "Product0", "import Part11\n", "", "c_11")
        self.recompiled("a property without one of its slices", job, "Verify", "w_ j0_ begins0", "w_ c_0.2 begins0", "mismatch")
        self.recompiled("partial closure for temporal checks", job, "Verify", "c_.1 w_ j0_", "c_0.1.1 w_ j0_", "mismatch")
        # The table has to have every reachable state, or a proof about it says nothing of the others.
        self.recompiled("a property without its slices", job, "Verify", "(Fast.reached starts c_.1)",
                        "(Fast.reached starts c_0.1.1)", "mismatch")
        verify = (job / "Verify.lean").read_text()
        inputs["Verify.lean"] = verify.replace("(holdsT_each judged_bound", "(Job.copied judged_bound").replace(
            "theorem verified", """theorem copied {g m scope c ks k} (bound : BoundT g m scope c) (older : SafeT g m scope ks)
    (h : ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j) : SafeT g m scope (k :: ks) := by
  obtain ⟨d, b, safe, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact h
  · exact holds i mem
theorem verified""").encode()
        assert inputs["Verify.lean"] != verify.encode()
        (job / "Verify.lean").write_bytes(inputs["Verify.lean"])
        check.compile_module(self.lean, self.lib, job, "Verify")
        self.rejected("a copy of holdsT_each", "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
        assert "missing proof dependency F0.V11.holdsT_each" in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()

        # The joined reduction must still inspect the final successor and way.
        slots = job / "slots_11.json"
        original = slots.read_bytes()
        hints = json.loads(original)
        hints["slots"][-1].pop()
        slots.write_text(json.dumps(hints))
        (job / "Part11.olean").unlink()
        self.rejected("missing final successor", "Part11 failed",
                      check.compile_module, self.lean, self.lib, job, "Part11")
        assert "(kernel)" in (job / "Part11.log").read_text() and not (job / "Part11.olean").exists()
        slots.write_bytes(original)
        check.compile_module(self.lean, self.lib, job, "Part11")

        proof["nodes"] = nodes
        ways = proof["ways"]
        assert len(ways) == plan["states"]
        proof["ways"] = ways[:-1]
        (job / "temporal.json").write_text(json.dumps(temporal))
        check.compile_module(self.lean, self.lib, job, "Product0Data")
        (job / "Part11.olean").unlink()
        self.rejected("missing final way", "Part11 failed",
                      check.compile_module, self.lean, self.lib, job, "Part11")
        assert "(kernel)" in (job / "Part11.log").read_text() and not (job / "Part11.olean").exists()
        proof["ways"] = ways

        # A failed arc can only be ignored for an impossible target guess.
        # Keep every start and deny every arc, including the viable ones.
        proof["empty"] = ["done"]
        (job / "temporal.json").write_text(json.dumps(temporal))
        check.compile_module(self.lean, self.lib, job, "Product0Data")
        (job / "Part00.olean").unlink()
        self.rejected("a viable arc denied", "Part00 failed",
                      check.compile_module, self.lean, self.lib, job, "Part00")
        assert "(kernel)" in (job / "Part00.log").read_text()

    def induction(self) -> None:
        """From the binary to the release: symbolic proofs in v1.1, from what the source says and nothing else."""
        run, home = self.run, self.home
        simple = self.added(SIMPLE)
        full = dict(status="verified-full", engine="induction", semantics="v1.1")
        assert run(simple, "eight", "verified-full", cwd=home) == full
        # No list has the model: another name and other bytes change nothing.
        text = (home / simple).read_text()
        assert text.count("model eight") == 1
        self.place("renamed.spock", text.replace("model eight", "model another") + "\n// more\n")
        assert run("renamed.spock", "another", "verified-full", cwd=home) == full
        # Force the induction route. A finite replay can also check standalone fairness.
        limit = ("--experimental-source-limit", "10000")
        scope = dict(omitted=[["fairness", 3]], constraints=[], pending=[])
        denied = run(PARTIES, "three_participants", "unverified", *limit)
        assert denied["reason"].startswith(CONSENT_REQUIRED) and denied["scope"] == scope
        assert run(PARTIES, "three_participants", "verified-projected", CONSENT, *limit) == dict(
            full, status="verified-projected", scope=scope)
        # 655,200 states, and too many starts for the kernel to list. The engine says only that they are too many.
        sent = self.sent(BAKERY, "two_procs")
        assert sent["engine"] == PAST and "symbolic" not in sent, sorted(sent)
        assert run(BAKERY, "two_procs", "verified-full") == dict(full, engine_comparison="not-compared")
        # 3,864 states within a constraint. Under this limit only the proof by induction is left.
        assert run(FIFO, "three_messages", "verified-full-constrained", "--experimental-source-limit", "2000") == dict(
            full, status="verified-full-constrained", scope=dict(omitted=[], constraints=[["constraints", 4]], pending=[]))
        # 70,001 states. The invariants alone are not inductive. With the author's own `inductive` they are.
        ledger = self.mutate("seventy.spock", STOCK, SEVENTY)
        assert run(ledger, "conserved", "verified-full", cwd=home) == dict(
            full, inductive=dict(position=6, names=["conservation", "nonnegative"]))
        # No fixture is known to the checker: from what these sources declare there is no certificate, although
        # `symbolic_boundary` proves the first with a fixture.
        stock = self.added(STOCK)
        for source, model, cwd in [(stock, "large", home), (VOUCHER, "transfer", ROOT)]:
            declared = self.finite(dict(graph=self.graph(source, cwd), model=model, consent=False, limit=2000, engine=PAST))
            assert declared["status"] == "unverified", (model, declared)
            assert declared["reason"].startswith("no symbolic certificate: "), (model, declared)
        # The proposer finds a proof of the first by itself. For `transfer` it needs nearly all of its limits, so what
        # it ends with there is no control.
        assert run(stock, "large", "verified-full", cwd=home) == full
        # A hint of the user's comes first, and a false one does not fall back on the symbolic proof.
        (home / "alarm.json").write_text(json.dumps(dict(
            policy="canonical-v11/1", model="eight", failure=["false", 0], states=[])))
        sent = self.sent(simple, "eight", HINT, str(home / "alarm.json"), cwd=home)
        assert sent["hint"]["model"] == "eight"
        assert run(simple, "eight", "unverified", HINT, str(home / "alarm.json"),
                   cwd=home)["reason"].startswith("hint rejected: ")

    def collisions(self) -> None:
        """A trace and a model past the cap. A violation that checks comes first, and a mutant gets no conclusion."""
        text = (ROOT / STOCK).read_text().replace("expect = invariant(State::conservation);", "")
        (self.home / "leaky.spock").write_text(text)
        for name, edit in [("unchanged", None), ("weak", WEAK), ("bad_write", BAD_WRITE), ("bad_route", BAD_ROUTE)]:
            changed = (ROOT / SIMPLE).read_text()
            if edit:
                assert changed.count(edit[0]) == 1, edit
                changed = changed.replace(*edit)
            self.place(f"mutant_{name}.spock", f"{changed}\n{(HINTS / 'models/simple.spock').read_text()}\n")
        # The unchanged model again, with a step property.
        eight = (HINTS / "models/simple.spock").read_text()
        added = eight.replace("State::inv];", "State::inv];\n    step_properties = [State::steady];")
        assert added != eight
        source = (ROOT / SIMPLE).read_text().replace(
            "impl State {", "impl State {\n    fn steady(self, next: State) -> Bool { true }", 1)
        self.place("mutant_steady.spock", f"{source}\n{added}\n")

        report = subprocess.run([self.binary, "check", "leaky.spock", "--model", "lost_unit", "--json", "--no-cache"],
                                cwd=self.home, stdout=subprocess.PIPE, timeout=60)
        engine = json.loads(report.stdout)
        graph = self.graph("leaky.spock", self.home)
        ask = lambda engine: self.finite(dict(  # noqa: E731
            graph=graph, model="lost_unit", consent=True, limit=2000, engine=engine))
        found = ask(engine)
        assert found["status"] == "refuted" and found["engine"] == "finite" and found["states"] == 3, found
        # An engine that calls an unsafe model too large gets no proof of it.
        for name, answer in [("no trace", PAST), ("only a verdict", dict(engine, trace=[], **PAST))]:
            lost = ask(answer)
            assert lost["status"] == "unverified" and lost["reason"].startswith("no symbolic "), (name, lost)
            print("unsafe model past the cap with", name + ":", lost["reason"][:120], flush=True)
        # The writer finds nothing for a mutant that loses the proof. Two safe sources pass in the same harness.
        over = lambda name, consent: self.finite(dict(  # noqa: E731
            graph=self.graph(f"mutant_{name}.spock", self.home), model="eight", consent=consent, limit=2000, engine=PAST))
        for name in ("unchanged", "weak", "bad_write", "bad_route"):
            proved = over(name, True)
            # In `bad_route` every process reads its other neighbour. That is the same ring the other
            # way round, so it is safe as well. A rule of v1.0.1 refused it for its text.
            if name in ("unchanged", "bad_route"):
                assert bare(proved) == dict(status="verified-full", engine="induction", semantics="v1.1"), proved
            else:
                assert proved["status"] == "unverified" and proved["reason"].startswith("no symbolic "), (name, proved)
            print("mutant past the cap,", name + ":", proved.get("reason", proved["status"])[:120], flush=True)
        # What the source lists is in the claim, without a word from anyone. So nothing is left open.
        assert bare(over("steady", False)) == dict(
            status="verified-full", engine="induction", semantics="v1.1", step_properties=dict(position=5, names=["steady"]))
        # Over the cap a step that breaks a property has no proof, also with the fixture that proves the real source.
        # The writer names the property.
        for name, edit in BAD_BEANS.items():
            self.mutate(f"beans_{name}.spock", BEANS, edit)
            hint = self.fixture(BEANS, "thousand_beans", f"beans_{name}.spock", self.home)
            try:
                self.job(f"beans-hinted-{name}", f"beans_{name}.spock", "thousand_beans", self.home, engine=PAST,
                         fixture=hint._replace(settings=("pin=1001",)))
            except check.Refusal as error:
                lost = str(error)
            else:
                raise AssertionError(name)
            assert lost.startswith("no symbolic certificate") and "monotonic_decrease" in lost, lost
            print("mutant of 501,500 states,", name + ":", lost[:160], flush=True)
        # Nor does the kernel take the certificate of the real source. For `greedy` only the steps are wrong.
        real, given = self.job("beans-real", BEANS, "thousand_beans", engine=PAST,
                               fixture=self.fixture(BEANS, "thousand_beans"))
        forced, given = self.job("beans-greedy", "beans_greedy.spock", "thousand_beans", self.home, propose=False, engine=PAST)
        for file in ("plan.json", "packet.json", "scope.json", "sym.json", "costs.jsonl"):
            shutil.copyfile(real / file, forced / file)
        try:
            check.prove(self.lean, self.lib, forced, given)
        except check.Refusal as error:
            part = str(error).removesuffix(" failed")
            print("a mutant of 501,500 states with a certificate rejected:", error, flush=True)
        else:
            raise AssertionError("greedy")
        assert "edgeRun" in (forced / f"{part}.lean").read_text(), part
        assert "(kernel)" in (forced / f"{part}.log").read_text() and not (forced / "Verify.olean").exists()
        # The writer is not trusted, so the kernel must refuse these mutants as well. It gets the
        # certificate that proves the unchanged source.
        good, given = self.job("mutant-unchanged", "mutant_unchanged.spock", "eight", self.home, engine=PAST)
        check.prove(self.lean, self.lib, good, given)
        for name in ("weak", "bad_write"):
            forced, given = self.job(f"mutant-{name}", f"mutant_{name}.spock", "eight", self.home, propose=False, engine=PAST)
            for file in ("plan.json", "packet.json", "sym.json", "costs.jsonl"):
                shutil.copyfile(good / file, forced / file)
            try:
                check.prove(self.lean, self.lib, forced, given)
            except check.Refusal as error:
                failed = (forced / f"{str(error).removesuffix(' failed')}.log").read_text()
                print("mutant past the cap,", name, "with a certificate rejected:", error, flush=True)
            else:
                raise AssertionError(name)
            assert "(kernel)" in failed, failed
            assert not (forced / "Verify.olean").exists()

    def symbolic_boundary(self) -> None:
        """Break a symbolic proof, its evidence and its eligibility in turn."""
        stock = self.added(STOCK)
        fixture = self.fixture(STOCK, "large", stock, self.home)
        # The hint of another source: there is no such model to take it from.
        self.job("inductive-crossed", stock, "large", self.home, propose=False, engine=PAST)
        crossed = self.home / "jobs/inductive-crossed"
        inputs = {p.name: p.read_bytes() for p in crossed.iterdir()}
        try:
            check.propose(self.lean, self.lib, crossed, inputs, fixture=fixture._replace(graph=self.graph(SIMPLE)))
        except check.Refusal as error:
            assert str(error).startswith("no symbolic certificate"), error
        else:
            raise AssertionError("the hint of another source")

        job, inputs = self.job("inductive", stock, "large", self.home, engine=PAST, fixture=fixture)
        packet = json.loads((job / "packet.json").read_text())
        assert (packet["semantics"], packet["strategy"], packet["states"]) == ("v1.1", "symbolic", 0), packet
        assert not (job / "cert.json").exists()
        cert = json.loads((job / "sym.json").read_text())
        check.prove(self.lean, self.lib, job, inputs)
        inspect = lambda: check.inspect_job(self.lean, self.lib, job, inputs)  # noqa: E731
        assert inspect()["status"] == "verified-full"
        log = (job / "Audit.log").read_text()
        assert log.count("(0 banned)") == 2 and "legacy 0/0, search 0/0" in log, log
        module, gate = GATES["symbolic"]
        (job / "Gate.lean").write_text(f"import Verify\nimport {module}\n{gate}\n")
        check.compile_module(self.lean, self.lib, job, "Gate")
        count = r"Job.verified: \d+ constants .*"
        assert re.findall(count, (job / "Gate.log").read_text()) == re.findall(count, log), log
        (job / "audited.json").unlink()

        # The certificate. The kernel must refuse each change, whatever the writer would have done.
        assert list(job.glob("Part*.lean"))
        other, _ = self.job("inductive-other", self.added(SIMPLE), "eight", self.home, engine=PAST)
        foreign = json.loads((other / "sym.json").read_text())
        # A hint is its shape, its facts, its predicate, the predicates that this one calls, and more.
        head, called, tail = cert["hint"][:4], cert["hint"][4], cert["hint"][5:]
        assert called, cert["hint"]

        for name, edit in [("another model's certificate", foreign),
                           ("another model's step", dict(cert, step=foreign["step"])),
                           ("no predicates", dict(cert, hint=[*head, [], *tail]))]:
            broken, given = self.job(f"broken {name}".replace(" ", "-"), stock, "large", self.home, engine=PAST,
                                     fixture=fixture)
            (broken / "sym.json").write_text(json.dumps(edit))
            try:
                check.prove(self.lean, self.lib, broken, given)
            except check.Refusal as error:
                failed = str(error).removesuffix(" failed")
                print(name, "rejected:", error, flush=True)
            else:
                raise AssertionError(name)
            assert "(kernel)" in (broken / f"{failed}.log").read_text(), (broken / f"{failed}.log").read_text()
            assert not (broken / "Verify.olean").exists()

        self.recompiled("missing symbolic piece", job, "Verify", "import Part0\n", "", "first0")
        check.compile_module(self.lean, self.lib, job, "Verify")

        # What is under the proof.
        verify = (job / "Verify.lean").read_text()
        for name, text, why in [
                ("certificate writer imported", "import SymHint\n" + verify, "second reader or search under"),
                ("closure theorem used", verify.replace("  claim (coverage", "  have _ := @F0.V11.Fast.safe\n"
                                                        "  claim (coverage"), "enumeration F0.V11.Fast.safe"),
                ("constrained closure theorem used", verify.replace(
                    "  claim (coverage", "  have _ := @F0.V11.closedC\n  claim (coverage"), "enumeration F0.V11.closedC"),
                ("closure theorem of the steps used", verify.replace(
                    "  claim (coverage", "  have _ := @F0.V11.safeS\n  claim (coverage"), "enumeration F0.V11.safeS")]:
            assert text != verify
            head = "import V11FastC\nimport V11ConstrainCert\n" if "closure" in name else ""
            (job / "Verify.lean").write_text(head + text)
            inputs["Verify.lean"] = (head + text).encode()
            check.compile_module(self.lean, self.lib, job, "Verify")
            self.rejected(name, "Audit failed", inspect)
            assert why in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()
        (job / "Verify.lean").write_text(verify)
        inputs["Verify.lean"] = verify.encode()
        check.compile_module(self.lean, self.lib, job, "Verify")

        self.detour(job, inputs, "SymInduct", "safe", inspect)

        # What the job says about itself.
        true = (job / "packet.json").read_text()
        for name, edit, why in [("a symbolic proof called a replay", dict(strategy="replay"), "evidence drift"),
                                ("a symbolic proof of some states", dict(states=70001), "evidence drift"),
                                ("a symbolic proof of a violation", dict(failure="deadlock"), "evidence drift"),
                                ("a symbolic proof in v1.0.1", dict(semantics="v1.0.1"), "unknown semantics v1.0.1")]:
            (job / "packet.json").write_text(json.dumps(dict(packet, **edit), separators=(",", ":")))
            self.rejected(name, "Audit failed", inspect)
            assert why in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()
        (job / "packet.json").write_text(true)
        (job / "cert.json").write_text(json.dumps(dict(policy="canonical-v11/1", model="large", failure=None, states=[])))
        self.rejected("a finite certificate beside it", "Audit failed", inspect)
        assert "evidence drift" in (job / "Audit.log").read_text()
        (job / "cert.json").unlink()
        # Without the engine's word that the model is too large nothing allows a symbolic proof, whoever wrote it.
        staged = inputs["engine.json"]
        for name, text in [("no word of the engine", b"null"), ("a closed set of the engine", b'{"states":[]}')]:
            (job / "engine.json").write_bytes(text)
            inputs["engine.json"] = text
            self.rejected(name, "strategy mismatch", inspect)
        (job / "engine.json").write_bytes(staged)
        inputs["engine.json"] = staged
        assert inspect()["status"] == "verified-full"

    def symbolic_steps(self) -> None:
        """Step properties of a model with 501,500 states, and a proof that says nothing about them."""
        scope = dict(omitted=[["fairness", 5], ["properties", 6]], constraints=[], pending=[])
        covered = dict(position=4, names=["monotonic_decrease", "loop_invariant"])
        # The safety proof alone still needs projection consent.
        safety = self.sent(BEANS, "thousand_beans")
        without = dict(safety, consent=False)
        denied, _ = check.induced(self.lean, self.lib, without, check.digest_of(without))
        assert denied["status"] == "unverified", denied
        assert denied["reason"].startswith(CONSENT_REQUIRED) and denied["scope"] == scope
        # The source states no invariant that is inductive, so what it declares gives no certificate.
        declared = self.finite(dict(graph=self.graph(BEANS), model="thousand_beans", consent=True, limit=2000, engine=PAST))
        assert declared["status"] == "unverified" and declared["reason"].startswith("no symbolic certificate: "), declared
        # With the same source and no projection consent the full command can also prove progress.
        full = self.run(BEANS, "thousand_beans", "verified-full", keep_receipt=True)
        assert full["step_properties"] == covered and full["receipt"]["invariants"] == "proposed", full
        assert full["progress"] == dict(request=full["receipt"]["request"], properties=2, strong=[False]), full
        assert full["engine_comparison"] == "not-compared", full

        job, inputs = self.job("symbolic-beans", BEANS, "thousand_beans", engine=PAST,
                               fixture=self.fixture(BEANS, "thousand_beans"))
        packet = json.loads((job / "packet.json").read_text())
        assert (packet["strategy"], packet["states"], packet["steps"]) == ("symbolic", 0, covered), packet
        check.prove(self.lean, self.lib, job, inputs)
        inspect = lambda: check.inspect_job(self.lean, self.lib, job, inputs)  # noqa: E731
        assert bare(inspect()) == dict(
            status="verified-projected", engine="induction", semantics="v1.1", scope=scope, step_properties=covered)
        log = (job / "Audit.log").read_text()
        assert log.count("(0 banned)") == 2 and "legacy 0/0, search 0/0" in log, log
        (job / "Gate.lean").write_text("import Verify\nimport SymAudit\n"
                                       '#eval auditSym ``Job.verified (`StepStatementV11.claim :: edgeNeeds) "gate"\n')
        check.compile_module(self.lean, self.lib, job, "Gate")
        count = r"Job.verified: \d+ constants .*"
        assert re.findall(count, (job / "Gate.log").read_text()) == re.findall(count, log), log
        print("symbolic steps", log.strip(), flush=True)
        (job / "audited.json").unlink()

        # The claim names the properties, so a proof about the states alone is none.
        verify = (job / "Verify.lean").read_text()
        about = "Sym.safeS hint around same_scope starts steps anything properties numbers judged_starts rfl kept"
        self.recompiled("a proof without its steps", job, "Verify", about, "Sym.safe hint around same_scope starts steps",
                        "type mismatch")
        edges = next(p.stem for p in job.glob("Part*.lean") if "theorem edge0 " in p.read_text())
        self.recompiled("missing piece of the steps", job, "Verify", f"import {edges}\n", "", "edge0")

        self.detour(job, inputs, "SymEdge", "safeS", inspect)

        # That proof fits the claim that omits them. The audit takes neither proof for the other claim.
        true = (job / "packet.json").read_text()
        omitted = dict(packet, steps=None, scope=dict(scope, omitted=[["step_properties", 4], *scope["omitted"]]))
        (job / "packet.json").write_text(json.dumps(omitted, separators=(",", ":")))
        self.rejected("a claim about the steps under a packet that omits them", "Audit failed", inspect)
        assert "type mismatch" in (job / "Audit.log").read_text().lower(), (job / "Audit.log").read_text()
        at = verify.index("theorem verified")
        narrow = verify[:at] + check.claimed(dict(steps=False, maps=False, temporal=False, past=False, branching=False, chances=False, confined=False, fair=False, behavior=False, composed=False), ".safe", "Sym.safe hint around same_scope starts steps") + "end Job\n"
        (job / "Verify.lean").write_text(narrow)
        inputs["Verify.lean"] = narrow.encode()
        check.compile_module(self.lean, self.lib, job, "Verify")
        (job / "packet.json").write_text(true)
        self.rejected("a claim about the states under a packet that covers the steps", "Audit failed", inspect)
        assert "type mismatch" in (job / "Audit.log").read_text().lower(), (job / "Audit.log").read_text()

    def symbolic_maps(self) -> None:
        """The requests of `refines` under an induction: for each a certificate, and pieces that the kernel checks."""
        job, inputs = self.job("inductive-maps", VOUCHER, "issue", engine=PAST, fixture=self.fixture(VOUCHER, "issue"))
        packet = json.loads((job / "packet.json").read_text())
        assert packet["strategy"] == "symbolic" and [e["open"] for e in packet["refinements"]] == [False], packet
        check.prove(self.lean, self.lib, job, inputs)
        inspect = lambda: check.inspect_job(self.lean, self.lib, job, inputs)  # noqa: E731
        found = inspect()
        assert (found["status"], found["engine"], said_of(found)) == ("verified-full", "induction", ["selected"]), found
        (job / "audited.json").unlink()

        verify = (job / "Verify.lean").read_text()
        piece = next(p.stem for p in job.glob("Part*.lean") if "theorem moved0x0 " in p.read_text())
        self.recompiled("missing piece of a request", job, "Verify", f"import {piece}\n", "", "moved0x0")
        whole = verify[verify.index("Sym.safeR hint"):verify.rindex(")")]
        self.recompiled("a proof without its requests", job, "Verify", whole, "Sym.safe hint around same_scope starts steps",
                        "type mismatch")
        self.detour(job, inputs, "SymRefine", "safeR", inspect)
        for name, edit in [("no requests", None), ("an open request", [dict(e, open=True) for e in packet["refinements"]])]:
            (job / "packet.json").write_text(json.dumps(dict(packet, refinements=edit), separators=(",", ":"), ensure_ascii=False))
            self.rejected(f"packet, {name}", "Audit failed", inspect)
            assert "evidence drift" in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()

    def handlers(self) -> None:
        """A model that binds effects is proved on its normal form, and the claim is about the source."""
        run, home = self.run, self.home
        bound = [dict(position=0, effect="Log", handler="Tail")]
        full = dict(status="verified-full", engine="finite", semantics="v1.1")
        assert run(LOGS, "tail", "verified-full") == dict(full, handlers=bound)
        assert run(LOGS, "mem", "verified-full")["handlers"][0]["handler"] == "Mem"
        assert run(COUNTERS, "m", "verified-full")["handlers"] == [dict(position=0, effect="Counter", handler="Cell")]
        # Settings keep the places of the source, where the binding is one of them. The normal form lacks it.
        method = ("    action write(self, k: Node)", """    fn low(self) -> Bool { self.round < 3 }
    fn most(self) -> Bool { self.round <= 3 }
    action write(self, k: Node)""")

        def extended(name: str, *settings: str) -> str:
            old = "    type Log = Tail;\n    init = State::init;\n    next = State::next;\n"
            return self.mutate(name, LOGS, method, (old, old + "".join(f"    {s};\n" for s in settings)))

        low = extended("handled_low.spock", "invariants = [State::low]", "expect = invariant(State::low)")
        denied = run(low, "tail", "unverified", cwd=home)
        scope = dict(omitted=[["expect", 4]], constraints=[], pending=[])
        assert denied["reason"].startswith(CONSENT_REQUIRED) and denied["scope"] == scope
        # The keys of the maps have a range, and its check is slot 0. The invariant is slot 1.
        first = {"predicateFalse": {"slot": 1}}
        bad = run(low, "tail", "refuted", CONSENT, cwd=home)
        assert (bad["failure"], bad["states"], bad["scope"], bad["handlers"]) == (first, 4, scope, bound)
        held = run(extended("handled_held.spock", "invariants = [State::most]", "constraints = [State::low]"), "tail",
                   "verified-full-constrained", cwd=home)
        assert held["scope"] == dict(omitted=[], constraints=[["constraints", 4]], pending=[])
        # The handler decides what an operation does.
        swapped = self.mutate("handled_swapped.spock", LOGS, method, ("Tail { last: x }", "Tail { last: x + 5 }"),
                              ("    type Log = Tail;\n", "    type Log = Tail;\n    invariants = [State::short];\n"),
                              ("    fn low(self)", "    fn short(self) -> Bool { all k: Node { self.seen[k] < 5 } }\n    fn low(self)"))
        assert run(swapped, "tail", "refuted", cwd=home)["failure"] == first

        job, inputs = self.job("handled", LOGS, "tail")
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        source = "SourceStatementV11.Claim Job.origin Job.model .Full [] (SourceStatementV11.pendingOf Job.origin Job.model) .safe"
        claim = ("ComposeStatementV11.Claim {} Job.model .finite [] [⟨{}⟩] .Full [] none [] "
                 "(ComposeStatementV11.pendingOf Job.normal Job.model .finite .safe) .safe")
        (job / "Forged.lean").write_text(
            f"import Verify\nexample : {claim.format('Job.origin', '\"Log\", \"Tail\", 0')} := Job.verified\n")
        check.compile_module(self.lean, self.lib, job, "Forged")
        for name, text, proof in [
                ("a claim about the normal form as one about the source", source, "inner"),
                ("a claim about the source as an ordinary one", source, "verified"),
                ("another handler", claim.format("Job.origin", '"Log", "Mem", 0'), "verified"),
                ("another place", claim.format("Job.origin", '"Log", "Tail", 1'), "verified"),
                ("the normal form for the source", claim.format("Job.subject", '"Log", "Tail", 0'), "verified")]:
            (job / "Forged.lean").write_text(f"import Verify\nexample : {text} := Job.{proof}\n")
            self.rejected(name, "Forged failed", check.compile_module, self.lean, self.lib, job, "Forged")
            assert "type mismatch" in (job / "Forged.log").read_text().lower(), (job / "Forged.log").read_text()
        packet = json.loads((job / "packet.json").read_text())
        for name, edit in [("no handlers", None), ("other handlers", [dict(bound[0], handler="Mem")])]:
            (job / "packet.json").write_text(json.dumps(dict(packet, handlers=edit), separators=(",", ":")))
            self.rejected(name, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            assert "evidence drift" in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()
        other, stage = self.job("handled-crossed", LOGS, "mem")
        self.lend(job, other)
        self.rejected("the proof for another handler", "Audit failed", check.inspect_job, self.lean, self.lib, other, stage)
        assert "type mismatch" in (other / "Audit.log").read_text().lower(), (other / "Audit.log").read_text()

    def assumptions(self) -> None:
        """A model without states gets an outcome of its own, and never one that is about states."""
        run, home = self.run, self.home
        keys = {"status", "semantics", "assumptions", "omitted"}
        checked = run(SUMS, "mc", "assumptions-checked")
        assert set(checked) == keys and checked["omitted"] == []
        assert [e["name"] for e in checked["assumptions"]] == ["max_nat_is_natural", "t1"]
        for source, model, failure in [
                (ASSUMED, "false_third", {"false": 2}), (ASSUMED, "false_twice", {"false": 1}),
                (ASSUMED, "fault_second", {"undefined": 1}), (ASSUMED, "fault_choose", {"undefined": 2}),
                (UNBOUNDED, "last_false", {"false": 1}), (UNBOUNDED, "last_divides", {"undefined": 0}),
                (UNBOUNDED, "tables_first", {"undefined": 0})]:
            found = run(source, model, "assumptions-refuted")
            assert set(found) == keys | {"failure"} and found["failure"] == failure, found
        for source, model in [(ASSUMED, "checked"), (ASSUMED, "repeated"), (ASSUMED, "past_range"),
                              (UNBOUNDED, "doubles")]:
            run(source, model, "assumptions-checked")
        # One place of a corpus source changes, and the outcome with it.
        line = "fn a_disjunction_is_no_conjunction() -> Bool {\n"
        for name, more, failure in [("false", "    1 == 2 && ", {"false": 1}), ("fault", "    1 / 0 == 1 && ", {"undefined": 1})]:
            mutant = self.mutate(f"maths_{name}.spock", MATHS, (line, line + more))
            assert run(mutant, "seven_values", "assumptions-refuted", cwd=home)["failure"] == failure
        # No claim covers `expect`, whatever it expects.
        assert run(ASSUMED, "expects_false", "unverified")["reason"].startswith(CONSENT_REQUIRED)
        assert run(ASSUMED, "expects_false", "assumptions-refuted", CONSENT)["omitted"] == [["expect", 4]]
        assert run(ASSUMED, "past_budget", "assumptions-refuted")["failure"] == {"false": 2}
        assert run(ASSUMED, "past_limit", "unverified")["reason"].startswith("engine refused: ")
        assert run(UNBOUNDED, "far", "unverified")["reason"].startswith("engine refused: ")
        (home / "none.json").write_text("{}")
        assert run(ASSUMED, "checked", "unverified", HINT, str(home / "none.json"))["reason"] == \
            "hint rejected: a model without states"
        # No rule shows this one, so the whole range would be listed. The limit of memory ends that, and there is no result.
        endless = home / "endless.spock"
        endless.write_text("fn halves() -> Bool { all n in 0..=1099511627776 { n / 2 <= n } }\n"
                           "model endless { assumptions = [halves]; }\n")
        kept, check.JOB_MEMORY = check.JOB_MEMORY, 3000
        try:
            answer = self.finite(dict(graph=self.graph("endless.spock", home), model="endless", consent=False, limit=2000,
                                      engine=None))
        finally:
            check.JOB_MEMORY = kept
        assert answer["status"] == "unverified" and answer["reason"].startswith("resource limit during "), answer
        assert answer["reason"].endswith(" for model endless at endless.spock byte 66"), answer
        # What the engine says saves work and proves nothing. Lean says the same without it, or if it is wrong.
        graph = self.graph(ASSUMED)
        for engine in (None, {"assumptions": "checked"}, {"assumptions": "undefined", "index": 3}, {"assumptions": "false", "index": 0}):
            answer = self.finite(dict(graph=graph, model="false_third", consent=False, limit=2000, engine=engine))
            assert (answer["status"], answer["failure"]) == ("assumptions-refuted", {"false": 2}), (engine, answer)

        job, inputs = self.job("assumed", ASSUMED, "false_third")
        check.prove(self.lean, self.lib, job, inputs)
        audit = lambda: check.inspect_job(self.lean, self.lib, job, inputs)  # noqa: E731
        assert audit()["status"] == "assumptions-refuted"
        # The theorem is about no state, so it is none of the claims about states.
        listed = 'AssumeStatementV11.Claim Job.subject Job.model [(⟨3, 0⟩, "yes")] [] '
        for name, claim in [
                ("safety", "F0.V11.SafeC Job.subject Job.model .full"),
                ("a full claim", "SourceStatementV11.Claim Job.subject Job.model .Full [] [] .safe"),
                ("a language claim", "LanguageStatementV11.Claim Job.subject Job.model (.source .Full [] [] .safe)"),
                ("a shorter list", listed + "(.assumptionFalse 2)"),
                ("another outcome", "∃ xs, AssumeStatementV11.Claim Job.subject Job.model xs [] .assumptionsChecked")]:
            proof = "⟨_, Job.verified⟩" if claim.startswith("∃") else "Job.verified"
            (job / "Forged.lean").write_text(f"import Verify\nimport Report\nexample : {claim} := {proof}\n")
            self.rejected(name, "Forged failed", check.compile_module, self.lean, self.lib, job, "Forged")
            assert "mismatch" in (job / "Forged.log").read_text().lower(), (job / "Forged.log").read_text()
        packet, found = ((job / f"{name}.json").read_text() for name in ("packet", "assume"))
        for name, file, text, why in [
                ("a checked packet", "packet", packet.replace('{"false":2}', '"checked"'), "evidence drift"),
                ("another place", "packet", packet.replace('{"false":2}', '{"false":1}'), "evidence drift"),
                ("other evidence", "assume", found.replace('"outcome":"false"', '"outcome":"checked"'), "type mismatch"),
                ("another kind", "assume", found.replace('"outcome":"false"', '"outcome":"undefined"'), "type mismatch"),
                ("states beside it", "cert", "{}", "states of a model without any")]:
            assert text not in (packet, found), name
            (job / f"{file}.json").write_text(text)
            self.rejected(name, "Audit failed", audit)
            assert why in (job / "Audit.log").read_text().lower(), (job / "Audit.log").read_text()
            (job / "cert.json").unlink(missing_ok=True)
            (job / "packet.json").write_text(packet)
            (job / "assume.json").write_text(found)
        assert audit()["failure"] == {"false": 2}
        # A plan is untrusted. This one says that the false entry is true.
        job, inputs = self.job("assumed-true", ASSUMED, "false_third")
        plan, found = (json.loads((job / f"{name}.json").read_text()) for name in ("plan", "assume"))
        found["plans"][2], found["outcome"] = json.loads(json.dumps(found["plans"][2]).replace("false", "true")), "checked"
        (job / "assume.json").write_text(json.dumps(found))
        (job / "plan.json").write_text(json.dumps(dict(plan, outcome="checked")))
        self.unproved("a false assumption", job, inputs)
        # A single quantifier leaf over both Booleans. For the false body
        # the first value passes and only the second refutes the equation.
        false_last = self.mutate("false_last.spock", MATHS, ("(f ==> g) == (!f || g)", "!f"))
        for name, values in [("whole", 2), ("short", 1), ("false-last", 2)]:
            source, cwd = (false_last, home) if name == "false-last" else (MATHS, ROOT)
            job, inputs = self.job(f"assumed-{name}", source, "seven_values", cwd)
            plan, found = (json.loads((job / f"{file}.json").read_text()) for file in ("plan", "assume"))
            assert all(set(entry) == {"leaf"} for entry in found["plans"]), found
            for entry in found["plans"][1:]:
                entry["leaf"]["id"] += 1
            split = dict(dom=dict(leaf=dict(id=0, result=[False, True])), result=True,
                         steps=[[values, dict(leaf=dict(id=1, result=True))]])
            found["plans"][0] = dict(onward=dict(first=[], body=dict(values=split)))
            (job / "assume.json").write_text(json.dumps(found))
            (job / "plan.json").write_text(json.dumps(dict(plan, micros=[0, *plan["micros"]])))
            if values == 1:
                self.unproved("a value that is left out", job, inputs)
                continue
            if name == "false-last":
                self.rejected("false second value", "Leaf0 failed", check.prove, self.lean, self.lib, job, inputs)
                log = (job / "Leaf0.log").read_text()
                assert "(kernel) application type mismatch" in log and "[V.bool true]" in log, log
                assert "'Job.leaf1.first'" not in log, log
                continue
            check.prove(self.lean, self.lib, job, inputs)
            assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "assumptions-checked"
            # Whole-leaf reduction has the same verdict. Require the proof to use both halves.
            (job / "QuantSplit.lean").write_text("""import Leaf0
open Lean in
run_cmd do
  let some (.thmInfo thm) := (← getEnv).find? `Job.leaf1 | throwError "missing quantifier leaf"
  let used := thm.value.getUsedConstants
  unless used.contains `Job.leaf1.first && used.contains `F0.V11.Piece.quant_more do
    throwError "unsplit quantifier leaf"
""")
            check.compile_module(self.lean, self.lib, job, "QuantSplit")

    def generics(self) -> None:
        """Generic functions and closures are proved on copies of them, and the claim is about the source."""
        run, home = self.run, self.home
        copies = dict(copies=[dict(function="map_seq", name="map_seq<Int, Int>")], idle=[])
        full = dict(status="verified-full", engine="finite", semantics="v1.1")
        assert run(BATCH, "calibrated_batch", "verified-full") == dict(full, generics=copies)
        scope = dict(omitted=[["expect", 4]], constraints=[], pending=[])
        denied = run(BATCH, "unclipped_gain", "unverified")
        assert denied["reason"].startswith(CONSENT_REQUIRED) and denied["scope"] == scope
        bad = run(BATCH, "unclipped_gain", "refuted", CONSENT)
        assert (bad["failure"], bad["states"], bad["scope"], bad["generics"]) == (SLOT, 4, scope, copies)
        assert self.exported(BATCH, "unclipped_gain")["trace"][-1]["state"]["readings"] == [4, 8, 12]
        # What the closure does decides, and so does what it captures.
        clamp = "clamp_reading(v * g, 10)"
        for name, new in [("limit", "clamp_reading(v * g, 11)"), ("capture", "clamp_reading(v * g, 10 * g)")]:
            changed = self.mutate(f"generic_{name}.spock", BATCH, (clamp, new))
            assert run(changed, "calibrated_batch", "refuted", cwd=home)["failure"] == SLOT
        fault = run(CLOSURES, "faults", "refuted")
        assert (fault["failure"], fault["states"]) == ({"predicateFault": {"slot": 0}}, 1)
        # Nothing calls `unused`, so the claim says nothing of it. It says nothing of the properties either.
        bounded = run(CLOSURES, "bounded", "verified-projected", CONSENT)
        assert (bounded["scope"]["omitted"], bounded["scope"]["constraints"]) == ([["properties", 5]], [["constraints", 3]])
        assert bounded["generics"]["idle"] == ["unused"] and len(bounded["generics"]["copies"]) == 10, bounded

        job, inputs = self.job("generic", BATCH, "calibrated_batch")
        check.prove(self.lean, self.lib, job, inputs)
        audit = lambda: check.inspect_job(self.lean, self.lib, job, inputs)  # noqa: E731
        assert bare(audit()) == dict(full, generics=copies)
        pending = "(SourceStatementV11.pendingOf Job.subject Job.model)"
        source = f"SourceStatementV11.Claim Job.origin Job.model .Full [] {pending} .safe"
        claim = ("ComposeStatementV11.Claim {} Job.model .finite {} [] .Full [] none [] "
                 "(ComposeStatementV11.pendingOf Job.normal Job.model .finite .safe) .safe")

        def forge(text: str, proof: str) -> None:
            (job / "Forged.lean").write_text(f"import Verify\nexample : {text} := Job.{proof}\n")
            check.compile_module(self.lean, self.lib, job, "Forged")

        forge(claim.format("Job.origin", "[]"), "verified")
        for name, text, proof in [
                ("a claim about the copies as one about the source", source, "inner"),
                ("a claim with copies as an ordinary one", source, "verified"),
                ("a function that is not idle", claim.format("Job.origin", '["map_seq"]'), "verified"),
                ("the first-order form for the source", claim.format("Job.subject", "[]"), "verified")]:
            self.rejected(name, "Forged failed", forge, text, proof)
            assert "type mismatch" in (job / "Forged.log").read_text().lower(), (job / "Forged.log").read_text()
        packet = (job / "packet.json").read_text()
        for name, edit in [("no generics", None), ("other copies", dict(copies, copies=[])),
                           ("an idle function", dict(copies, idle=["map_seq"]))]:
            (job / "packet.json").write_text(json.dumps(dict(json.loads(packet), generics=edit), separators=(",", ":")))
            self.rejected(name, "Audit failed", audit)
            assert "evidence drift" in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()
        # The same verdict and the same copies, from another closure.
        lower = self.mutate("generic_lower.spock", BATCH, (clamp, "clamp_reading(v * g, 9)"))
        other, stage = self.job("generic-crossed", lower, "calibrated_batch", cwd=home)
        self.lend(job, other)
        self.rejected("the proof for another closure", "Audit failed", check.inspect_job, self.lean, self.lib, other, stage)
        assert "type mismatch" in (other / "Audit.log").read_text().lower(), (other / "Audit.log").read_text()

    def composed(self) -> None:
        """Handlers, generic functions, steps and refinements of one model, in one claim in the places of the source."""
        run = self.run
        mail = dict(copies=[dict(function="count", name="count<0..=1>"), dict(function="map_seq", name="map_seq<0..=1, Int>")],
                    idle=[])
        plain = dict(copies=[dict(function="total", name="total<Int>")], idle=[])
        net = lambda at, name="Slot": dict(position=at, effect="Net", handler=name)  # noqa: E731
        clock = lambda at: dict(position=at, effect="Clock", handler="Wrap")  # noqa: E731
        steps = lambda at, *names: dict(position=at, names=list(names))  # noqa: E731
        holds, fails, left, fair = "selected", "selected", "selected open", "fair open"
        full, less, bounded = "verified-full", "verified-projected", [["step_constraints", 3]]
        for source, model, status, handlers, stepped, requests, failure, length, constraints in [
                (MAIL, "hg", full, [net(0), clock(1)], None, [], None, 0, []),
                (MAIL, "hg_false", "refuted", [net(0), clock(1)], None, [], {"predicateFalse": {"slot": 2}}, 3, []),
                (MAIL, "hr", full, [net(0), clock(2)], None, [holds], None, 0, []),
                (MAIL, "hgr", full, [clock(1), net(3, "Bag")], steps(5, "grows", "counts"), [holds, holds], None, 0, []),
                (MAIL, "one_fails", "refuted", [net(0), clock(3)], None, [fair, fails, left], failing("Step", 4, 1), 3, []),
                # Without a fairness of its own the model may stop after it sends, and the fair request fails there.
                (MAIL, "one_open", "refuted", [net(0), clock(3)], None, [left, "fair"],
                 {"fairnessFalse": dict(position=4, index=1, clause=0)}, 2, []),
                (MAIL, "steps_false", "refuted", [net(0), clock(1)], steps(4, "grows", "posts"), [],
                 {"stepPropertyFalse": {"slot": 1}}, 3, []),
                (MAIL, "bounded", "verified-full-constrained", [net(0), clock(2)], steps(5, "counts"), [holds], None, 0, bounded),
                (MAIL, "excluded_edge", "refuted", [net(0), clock(2)], steps(5, "early"), [], STEP_SLOT, 3, bounded),
                (MAIL, "asks_nothing", full, [net(0), clock(1)], None, [], None, 0, []),
                (PLAIN, "grows", full, None, steps(3, "heavier"), [holds], None, 0, []),
                (PLAIN, "without", full, None, steps(3, "heavier"), [], None, 0, []),
                (PLAIN, "other", "refuted", None, steps(3, "heavier"), [left, fails], failing("Step", 4, 1), 2, []),
                (PLAIN, "again", full, None, steps(3, "heavier"), [holds], None, 0, [])]:
            open_ = [said for said in requests if said.endswith(" open")]
            found = run(source, model, status, *([CONSENT] if open_ else []))
            assert (found.get("handlers"), found["generics"]) == (handlers, mail if source == MAIL else plain), found
            assert (found.get("step_properties"), said_of(found)) == (stepped, requests), found
            assert (found.get("failure"), found.get("states", 0)) == (failure, length), found
            scope = found.get("scope", dict(omitted=[], constraints=[], pending=[]))
            assert scope["constraints"] == constraints and len(scope["pending"]) == len(open_), found
            assert scope["omitted"] == ([["refines", 4]] if open_ else []), found
        bag = [clock(1), net(3, "Bag")]
        self.tampered("a request that fails, as another", "result['failure']['refinementStep']['index'] = 2",
                      "refinement drift", MAIL, "one_fails")
        self.tampered("the open request as decided", "result['refinements'][0]['open'] = False", "refinement drift",
                      MAIL, "one_open")
        self.tampered("one step property less", "result['step_properties']['names'].pop()", "step property drift", MAIL, "hgr")

        job, inputs = self.job("composed", MAIL, "hgr")
        check.prove(self.lean, self.lib, job, inputs)
        audit = lambda: check.inspect_job(self.lean, self.lib, job, inputs)  # noqa: E731
        assert audit()["status"] == full
        # The statement about a normal form says nothing of the properties, so evidence about one has no place here.
        (job / "temporal.json").write_text('{"properties":{}}')
        self.rejected("properties of a normal form", "Audit failed", audit)
        assert "properties of a normal form" in (job / "Audit.log").read_text(), (job / "Audit.log").read_text()
        (job / "temporal.json").unlink()
        good = dict(origin="Job.origin", idle="[]", bound='[⟨"Clock", "Wrap", 1⟩, ⟨"Net", "Bag", 3⟩]',
                    steps="sourceListing%", asked="sourceStandings%")

        def forge(**edit: str) -> None:
            text = ("ComposeStatementV11.Claim {origin} Job.model .finite {idle} {bound} .Full [] {steps} {asked} "
                    "(ComposeStatementV11.pendingOf Job.normal Job.model .finite .safe) .safe").format(**dict(good, **edit))
            (job / "Forged.lean").write_text(f"import Verify\nexample : {text} := Job.verified\n")
            check.compile_module(self.lean, self.lib, job, "Forged")

        forge()
        for name, edit in [("the places of the normal form for the steps", dict(steps="listing%")),
                           ("the places of the normal form for the requests", dict(asked="standings%")),
                           ("no steps", dict(steps="none")), ("no requests", dict(asked="[]")),
                           ("a handler less", dict(bound='[⟨"Net", "Bag", 3⟩]')),
                           ("another handler", dict(bound=good["bound"].replace("Bag", "Slot"))),
                           ("the handlers at each other's places", dict(bound='[⟨"Clock", "Wrap", 3⟩, ⟨"Net", "Bag", 1⟩]')),
                           ("a function that is not idle", dict(idle='["count"]')),
                           ("the normal form for the source", dict(origin="Job.subject"))]:
            self.rejected(name, "Forged failed", lambda edit=edit: forge(**edit))
            assert "mismatch" in (job / "Forged.log").read_text().lower(), (name, (job / "Forged.log").read_text())
        packet = json.loads((job / "packet.json").read_text())
        assert (packet["handlers"], packet["steps"]["position"]) == (bag, 5), packet
        for name, edit in [("no handlers", dict(handlers=None)), ("no generics", dict(generics=None)),
                           ("the steps at another place", dict(steps=dict(packet["steps"], position=3))),
                           ("a request at another place", dict(refinements=[dict(e, position=4) for e in packet["refinements"]])),
                           ("no requests", dict(refinements=None)), ("no steps", dict(steps=None))]:
            (job / "packet.json").write_text(json.dumps(dict(packet, **edit), separators=(",", ":"), ensure_ascii=False))
            self.rejected(name, "Audit failed", audit)
            why = "a claim about everything without the step properties" if name == "no steps" else "evidence drift"
            assert why in (job / "Audit.log").read_text(), (name, (job / "Audit.log").read_text())

    def imported_refinements(self) -> None:
        """Two instances of one spec disagree on which part of the refinement fails."""
        source = "spock/crates/spock_types/tests/files/pairs.spock"
        # Both imported constant bindings precede the four local settings.
        step = self.run(source, "counted", "refuted", room=())
        assert step["failure"] == failing("Step", 6), step
        fair = self.run(source, "small_counted", "refuted", room=())
        assert fair["failure"]["fairnessFalse"]["position"] == 6, fair
        assert said_of(step) == said_of(fair) == ["fair"], (step, fair)

    def fair(self) -> None:
        """The requests whose specs state a fairness: each holds, fails on a behavior or on a step, or stays open."""
        run = self.run
        self.imported_refinements()
        holds, fails, left, plain = "fair", "fair", "fair open", "selected open"
        full, less, shut = "verified-full", "verified-projected", [["fairness", 2]]
        clause = lambda at, index=0, position=3: {"fairnessFalse": dict(position=position, index=index, clause=at)}  # noqa: E731
        sway, open_ = dict(back=0, states=[dict(x=0), dict(x=1)]), [["fairness", 2], ["refines", 3]]
        for model, status, requests, failure, lasso, omitted in [
                ("arrives", full, [holds], None, None, []), ("named", full, [holds], None, None, []),
                ("closing", full, [holds], None, None, []), ("pairs", full, [holds], None, None, []),
                ("bound", full, [holds], None, None, []), ("asked", full, [holds], None, None, []),
                ("cycle", "refuted", [fails], clause(0), sway, []), ("strong_goal", "refuted", [fails], clause(0), sway, []),
                ("each", "refuted", [fails], clause(1), sway, []),
                ("idle", "refuted", [fails], clause(0, position=2), dict(back=None, states=[dict(x=0)]), []),
                ("several", "refuted", [fails, plain, left], clause(0), sway, open_),
                # A start or a step that is none of the spec says nothing of any behavior.
                ("wrong_step", "refuted", [fails], failing("Step", 3), None, shut),
                ("wrong_start", "refuted", [fails], failing("Start", 3), None, shut),
                # A clause of the model that stands for nothing is one that the claim does not cover.
                ("nothing_model", less, [holds], None, None, shut)]:
            found = run(FAIRLY, model, status, *([CONSENT] if omitted else []))
            assert said_of(found) == requests and found.get("failure") == failure, found
            assert found["fair"].get("lasso") == lasso, found
            assert [e["open"] for e in found["fair"]["requests"]] == [said.endswith(" open") for said in requests], found
            assert [k for k, _ in found.get("scope", dict(omitted=[]))["omitted"]] == [k for k, _ in omitted], found
        assert run(FAIRLY, "nothing_model", "unverified")["reason"].startswith(CONSENT_REQUIRED)
        assert run(FAIRLY, "asked", full)["temporal"]["properties"] == judged(True, position=5)
        # Lean has no meaning for these, or no fair behavior goes on. An older claim leaves the request open.
        for model in ["nothing_goal", "faulty_goal", "faulty_domain", "faulty_map", "trapped", "constrained"]:
            found = run(FAIRLY, model, less, CONSENT)
            assert said_of(found) == [left] and "fair" not in found and found["scope"]["omitted"] == open_, found
        # A clause that watches a part of the state, of the spec or of the model, goes by the one reading of the fairness.
        for model, views in [("viewed", []), ("viewed_model", [dict(position=2, index=0)])]:
            found = run(FAIRLY, model, full)
            assert said_of(found) == [holds] and "fair" not in found and found["behavior"]["views"] == views, found
            assert [e["open"] for e in found["behavior"]["requests"]] == [False], found
        assert run(FAIRLY, "state_first", "refuted", CONSENT)["failure"] == SLOT
        assert run(FAIRLY, "endless", "unverified")["reason"].startswith("engine refused: ")
        # One clause for each process, of the model and of the spec.
        for model, status, requests, failure in [("every", full, [holds, holds], None), ("some_process", full, [holds, holds], None),
                                                 ("one", "refuted", [fails, left], clause(1, position=5))]:
            found = run(PROCS, model, status, CONSENT)
            assert (said_of(found), found.get("failure")) == (requests, failure), found
            assert len(found["fair"]["requests"][0]["standing"]["selected"]) == 2, found

        fair, drift = "result['fair']", "fairness drift"
        for name, edit, why in [
                ("a stale digest", f"{fair}['request'] = '0' * 64", "stale fairness receipt"),
                ("a loop past the end", f"{fair}['lasso']['back'] = 7", "lasso drift"), ("no lasso", f"del {fair}['lasso']", "lasso drift"),
                ("another clause", "result['failure']['fairnessFalse']['clause'] = 1", drift),
                ("a behavior as a step", "result['failure'] = dict(refinementStep=dict(position=3, index=0)); "
                 f"del {fair}['lasso']; result['scope']['omitted'] = [['fairness', 2]]",
                 "engine disagrees: it does not find that refinement 0 fails so"),
                ("no word on the fairness", f"del {fair}", "swapped statement"),
                ("a failure as a proof", f"del {fair}['lasso'], result['failure'], result['states'], result['scope']; "
                 "result['status'] = 'verified-full'", "engine disagrees: it does not find that refinement 0 holds")]:
            self.tampered(name, edit, why, FAIRLY, "cycle")
        self.tampered("a gap as a proof", f"{fair}['requests'][0]['standing'] = 'constrained'", drift, FAIRLY, "arrives")

    def fair_boundary(self) -> None:
        """Break the evidence about a fair request, and what the packet says of it."""
        def refused(name: str, job: Path, inputs: dict, why: str) -> None:
            self.rejected(name, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            assert why in (job / "Audit.log").read_text().lower(), (name, (job / "Audit.log").read_text()[:2000])
            (job / "audited.json").unlink(missing_ok=True)

        def write(job: Path, name: str, data: dict) -> None:
            (job / name).write_text(json.dumps(data, separators=(",", ":"), ensure_ascii=False))

        def proposed(name: str, model: str, route: str) -> tuple[Path, dict]:
            job, inputs = self.job(name, FAIRLY, model, engine=self.exported(FAIRLY, model))
            plan = json.loads((job / "plan.json").read_text())
            assert (plan["fair"], plan["route"]) == (True, route), (name, plan)
            check.prove(self.lean, self.lib, job, inputs)
            return job, inputs

        def packets(job: Path, inputs: dict, edits: list) -> None:
            packet = json.loads((job / "packet.json").read_text())
            for name, edit in edits:
                write(job, "packet.json", dict(packet, **edit(packet)))
                refused(f"packet, {name}", job, inputs, "evidence drift")
            write(job, "packet.json", packet)

        # A clause that fails on a behavior.
        job, inputs = proposed("clause", "each", "clause")
        good = json.loads((job / "clause.json").read_text())
        entry = good["requests"]["3.0"]
        loop = entry["lasso"]
        for name, edit, why in [
                ("the clause that it keeps", dict(entry, clause=0), "(kernel)"), ("no such clause", dict(entry, clause=2), "(kernel)"),
                ("a loop that stutters", dict(entry, lasso=dict(loop, back=None)), "(kernel)"),
                ("only the start", dict(entry, lasso=dict(states=loop["states"][:1], back=None)), "(kernel)")]:
            write(job, "clause.json", dict(good, requests={"3.0": edit}))
            (job / "Verify.olean").unlink(missing_ok=True)
            self.rejected(f"clause, {name}", "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
            assert why in (job / "Verify.log").read_text(), (name, (job / "Verify.log").read_text()[:2000])
        write(job, "clause.json", good)
        check.compile_module(self.lean, self.lib, job, "Verify")
        packets(job, inputs, [
            ("a stale digest", lambda p: dict(fair=dict(p["fair"], request="0" * 64))),
            ("no loop", lambda p: dict(fair=dict(p["fair"], lasso=None))),
            ("nothing about the fairness", lambda p: dict(fair=None)),
            ("another clause", lambda p: dict(failure={"fairnessFalse": dict(position=3, index=0, clause=0)})),
            ("no failure", lambda p: dict(failure=None))])
        for extra, why in [("cert", "two certificates"), ("fair", "proofs beside a lasso")]:
            write(job, f"{extra}.json", good)
            refused(f"a clause and {extra}.json", job, inputs, why)
            (job / f"{extra}.json").unlink()
        assert check.inspect_job(self.lean, self.lib, job, inputs)["failure"] == {
            "fairnessFalse": dict(position=3, index=0, clause=1)}

        # Both requests have the same paths. A different proof of the second
        # request must also work, but the first cannot cover a broken second.
        job, inputs = self.job("shared-ways", PROCS, "every", engine=self.exported(PROCS, "every"))
        plan = json.loads((job / "plan.json").read_text())
        write(job, "plan.json", dict(plan, fairPieces=True, ms=0))
        fair = json.loads((job / "fair.json").read_text())
        first, second = [fair["requests"][key]["proof"]["ways"] for key in plan["keeping"]]
        assert first == second
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        steps = [way for _, way in second if isinstance(way, list)]
        for way in steps:
            way[0] += 1  # Still strictly decreasing towards each loop.
        write(job, "fair.json", fair)
        check.compile_module(self.lean, self.lib, job, "Subject")
        check.compile_module(self.lean, self.lib, job, "Fair")
        steps[-1][0] = 0
        write(job, "fair.json", fair)
        check.compile_module(self.lean, self.lib, job, "Subject")
        (job / "Fair.olean").unlink()
        self.rejected("invalid second path", "Fair failed", check.compile_module, self.lean, self.lib, job, "Fair")
        assert "(kernel)" in (job / "Fair.log").read_text()

        # A request that holds, beside a property that does.
        job, inputs = proposed("kept", "asked", "whole")
        good = json.loads((job / "fair.json").read_text())
        proof = good["requests"]["3.0"]["proof"]
        assert {"ways", "stations", "images", "graphs"} <= set(proof), list(proof)
        # The same request in pieces. Both indexes must cover the whole
        # tree, even when every remaining list entry is well formed.
        pieces, staged = self.job("kept-pieces", FAIRLY, "asked", engine=self.exported(FAIRLY, "asked"))
        plan = json.loads((pieces / "plan.json").read_text())
        write(pieces, "plan.json", dict(plan, fairPieces=True))
        check.prove(self.lean, self.lib, pieces, staged)
        assert check.inspect_job(self.lean, self.lib, pieces, staged)["status"] == "verified-full"
        for field in ("ways", "stations"):
            missing = dict(proof, **{field: proof[field][1:]})
            write(pieces, "fair.json", dict(good, requests={"3.0": dict(proof=missing)}))
            check.compile_module(self.lean, self.lib, pieces, "Subject")
            (pieces / "Covers0.olean").unlink(missing_ok=True)
            self.rejected(f"missing entry in {field}", "Covers0 failed", check.compile_module,
                          self.lean, self.lib, pieces, "Covers0")
            assert "(kernel)" in (pieces / "Covers0.log").read_text()
        other = self.home / "jobs" / "kept-broken"
        for field in ("ways", "stations", "images", "graphs"):
            shutil.copytree(job, other)
            for made in other.glob("*.olean"):
                made.unlink()
            write(other, "fair.json", dict(good, requests={"3.0": dict(proof=dict(proof, **{field: proof[field][1:]}))}))
            try:
                check.prove(self.lean, self.lib, other, dict(inputs))
            except check.Refusal as error:
                failed = re.fullmatch(r"(Subject|Keep) failed", str(error))
                assert failed, (field, error)
                print(f"a proof without one of its {field}", "rejected:", error, flush=True)
            else:
                raise AssertionError(field)
            shutil.rmtree(other)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        (job / "audited.json").unlink()
        packets(job, inputs, [
            ("a stale digest", lambda p: dict(fair=dict(p["fair"], request="0" * 64))),
            ("an open request", lambda p: dict(fair=dict(p["fair"], requests=[dict(e, open=True) for e in p["fair"]["requests"]]))),
            ("a fairness less", lambda p: dict(fair=dict(p["fair"], fairness=p["fair"]["fairness"][:1]))),
            ("nothing about the fairness", lambda p: dict(fair=None)), ("nothing about the property", lambda p: dict(temporal=None))])
        # Without the evidence of the fairness the job is about an older claim, which this theorem is not.
        (job / "fair.json").rename(job / "aside.json")
        refused("a proof without its evidence", job, inputs, "mismatch")
        (job / "aside.json").rename(job / "fair.json")
        for name, claim in [
                ("the statement about the properties", "TemporalStatementV11.Claim Job.subject Job.model .Full [] none standings% "
                 "(TemporalStatementV11.pendingOf Job.subject Job.model (.holds [⟨5, 0⟩])) answers% (.holds [⟨5, 0⟩])"),
                ("no request", "FairRefineStatementV11.Claim Job.subject Job.model .Full [] none standings% fairs% "
                 "(FairRefineStatementV11.pendingOf Job.subject Job.model (.holds [⟨5, 0⟩] [])) answers% (.holds [⟨5, 0⟩] [])")]:
            (job / "Forged.lean").write_text(f"import Verify\nexample : {claim} := Job.verified\n")
            self.rejected(f"a claim, {name}", "Forged failed", check.compile_module, self.lean, self.lib, job, "Forged")
            assert "mismatch" in (job / "Forged.log").read_text().lower(), (job / "Forged.log").read_text()
        # The module that finds proofs may not be under one.
        text = (job / "Verify.lean").read_text()
        inputs["Verify.lean"] = ("import V11FairRefineSearch\n" + text).encode()
        (job / "Verify.lean").write_bytes(inputs["Verify.lean"])
        check.compile_module(self.lean, self.lib, job, "Verify")
        refused("the search for fair requests imported", job, inputs, "second reader or search under")
        inputs["Verify.lean"] = text.encode()
        (job / "Verify.lean").write_text(text)
        check.compile_module(self.lean, self.lib, job, "Verify")
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        # Lean finds this one against the word that it holds. The job is about what it finds, for the binary to withhold.
        lied, _ = self.job("lied", FAIRLY, "cycle", engine=dict(self.exported(FAIRLY, "cycle"), fair=["holds"]))
        assert json.loads((lied / "packet.json").read_text())["failure"] == {
            "fairnessFalse": dict(position=3, index=0, clause=0)}
        # Split two fair requests. The middle way is the map's root, so it
        # belongs to neither subtree. It must still be checked exactly as a leaf is.
        job, inputs = self.job("split-fair", PROCS, "every", engine=self.exported(PROCS, "every"))
        plan = json.loads((job / "plan.json").read_text())
        write(job, "plan.json", dict(plan, fairPieces=True, ms=2 * check.PART_SECONDS / check.KERNEL_RATE))
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        fair = json.loads((job / "fair.json").read_text())
        ways = fair["requests"][plan["keeping"][1]]["proof"]["ways"]
        root = ways[len(ways) // 2]
        root[1] = [0, root[0]]  # No step can decrease zero.
        write(job, "fair.json", fair)
        check.compile_module(self.lean, self.lib, job, "Subject")
        (job / "Fair1.olean").unlink()
        self.rejected("invalid way at the split", "Fair1 failed", check.compile_module, self.lean, self.lib, job, "Fair1")
        assert "(kernel)" in (job / "Fair1.log").read_text()

        # A duplicate successor still lets a way take the chosen step. The
        # station must nevertheless agree exactly with the legal steps.
        job, inputs = self.job("station-steps", PROCS, "every", engine=self.exported(PROCS, "every"))
        plan = json.loads((job / "plan.json").read_text())
        write(job, "plan.json", dict(plan, fairPieces=True, ms=0))
        check.prove(self.lean, self.lib, job, inputs)
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full"
        fair = json.loads((job / "fair.json").read_text())
        proof = fair["requests"][plan["keeping"][0]]["proof"]
        v, step = next((v, y) for v, y in proof["ways"] if isinstance(y, list))
        successors = next(row[2] for w, row in proof["stations"] if v == w)
        assert step[1] in successors
        successors.append(step[1])
        write(job, "fair.json", fair)
        check.compile_module(self.lean, self.lib, job, "Subject")
        (job / "Fair.olean").unlink()
        self.rejected("duplicate successor", "Fair failed", check.compile_module, self.lean, self.lib, job, "Fair")
        assert "(kernel)" in (job / "Fair.log").read_text()

    def fair_corpus(self) -> None:
        """The checks of a closure with many states are modules of their own, one of the corpus here."""
        found = self.run(PAR, "mc", "verified-full")
        assert said_of(found) == ["fair"] and len(found["fair"]["fairness"]) == 2, found

    def floats(self) -> None:
        """IEEE 754 by its bits, from the engine's wires to the kernel. No JSON number stands for a float."""
        run = self.run
        assert run(DRIFT, "exact_rational_sum", "verified-full") == dict(
            status="verified-full", engine="finite", semantics="v1.1")
        scope = dict(omitted=[["expect", 4]], constraints=[], pending=[])
        for model, states in [("f32_accumulation_drift", 11), ("f16_overflow_nan", 13)]:
            assert run(DRIFT, model, "unverified")["reason"].startswith(CONSENT_REQUIRED)
            bad = run(DRIFT, model, "refuted", CONSENT)
            assert (bad["failure"], bad["states"], bad["scope"]) == (SLOT, states, scope)
        assert run(FLOATS, "nan_bad", "refuted")["states"] == 2
        assert run(FLOATS, "zeros_bad", "refuted")["failure"] == {"predicateFalse": {"slot": 1}}
        assert len(run(MEANING, "meaning", "assumptions-checked")["assumptions"]) == 4
        assert run(MEANING, "unequal", "assumptions-refuted")["failure"] == {"false": 1}

        # Under a budget of one state only the engine's answer can give a verdict.
        def answer(source: str, model: str, engine: dict) -> dict:
            return self.finite(dict(graph=self.graph(source), model=model, consent=True, limit=1, engine=engine))

        for source, model, field, last, changes in [
                (DRIFT, "f32_accumulation_drift", "fp_sum", [32, 0x3F800001],
                 dict(bit=[32, 0x3F800000], width=[64, 0x3F800001], number=1.0000001192092896, large=[32, 1 << 32])),
                (DRIFT, "f16_overflow_nan", "gain_f16", [16, 0x7C00],
                 dict(bit=[16, 0x7BFF], width=[32, 0x7C00], text="Infinity", sign=[16, 0xFC00])),
                (FLOATS, "nan_bad", "a", [32, 0x7FC00000],
                 dict(payload=[32, 0x7FC00001], sign=[32, 0xFFC00000], text="NaN", width=[16, 0x7E00]))]:
            engine = self.exported(source, model)
            state = engine["trace"][-1]["state"]
            assert state[field] == last, state
            assert answer(source, model, engine)["status"] == "refuted"
            for name, value in changes.items():
                state[field] = value
                assert answer(source, model, engine)["reason"] == UNTRIED, (model, name)
                print("a float with another", name, "ignored", flush=True)
        engine = self.exported(FLOATS, "zeros")
        nodes = engine["certificate"]["nodes"]
        zeros = sorted((node["Struct"][1][0]["Float"] for node in nodes), key=lambda f: f[1])
        assert zeros == [[32, 0], [32, 1 << 31]]
        assert answer(FLOATS, "zeros", engine)["status"] == "verified-full"
        minus = next(node["Struct"][1] for node in nodes if node["Struct"][1][0]["Float"][1])
        for name, value in dict(sign=[32, 0], width=[64, 1 << 63], number=-0.0).items():
            minus[0] = {"Float": value}
            assert answer(FLOATS, "zeros", engine)["reason"] == UNTRIED, name
            print("a zero with another", name, "ignored", flush=True)
        # The report of an ordinary check has numbers for floats, so it is no hint here.
        (self.home / "drift.json").write_text(json.dumps(self.report(DRIFT, "f32_accumulation_drift")))
        assert run(DRIFT, "f32_accumulation_drift", "unverified", CONSENT, HINT,
                   str(self.home / "drift.json"))["reason"].startswith("hint rejected: ")
        # Past the reader, the kernel compares every bit.
        job, inputs = self.job("float-bit", DRIFT, "f32_accumulation_drift")
        cert = (job / "cert.json").read_text()
        assert cert.count(str(0x3F800001)) == 1
        (job / "cert.json").write_text(cert.replace(str(0x3F800001), str(0x3F800002)))
        try:
            check.prove(self.lean, self.lib, job, inputs)
        except check.Refusal as error:
            failed = re.fullmatch(r"(Part\d+|Verify) failed", str(error))
            assert failed and "(kernel)" in (job / f"{failed[1]}.log").read_text(), error
        else:
            raise AssertionError("another bit")

    def unproved(self, name: str, job: Path, inputs: dict) -> None:
        try:
            check.prove(self.lean, self.lib, job, inputs)
        except check.Refusal as error:
            assert re.fullmatch(r"(Leaf\d+|Verify) failed", str(error)), error
            print(name, "rejected:", error, flush=True)
        else:
            raise AssertionError(name)

    def defaults(self) -> None:
        """What an attempt depends on: the source, and settings that are the same for every model."""
        # Neither the binary nor anything that it starts names a hint, a template or a table of models.
        binary = ROOT / "spock/crates/spock/src/source_certificate.rs"
        writers = [HINTS / "SymHint.lean", HINTS / "native.py", HINTS.parent / "v11_rank/RankHint.lean"]
        for path in [binary, check.HERE / "check.py", *check.HERE.glob("*.lean"), *writers]:
            text = path.read_text()
            for word in ("symbolic.tsv", "targets.tsv", "hints/", "templates/", "v11_sym/models", "corpus.tsv"):
                assert word not in text, (path.name, word)
            # Nor a source by its name, or by a digest of its text. The tests in the binary do name some.
            code = text.partition("#[cfg(test)]\nmod tests")[0]
            assert not re.search(r"\.spock\b|\b[0-9a-f]{40,}\b", code), path.name
        assert not (check.HERE / "symbolic.tsv").exists()
        # The candidates are what the author states of the states, with the base models, and nothing is added to them.
        graph = self.graph(RINGS)
        items = {x["Model"]["name"]["text"]: x["Model"] for x in graph["files"][0]["ast"]["items"] if "Model" in x}
        settings = {x["Set"]["key"]["text"]: x["Set"]["value"]["kind"] for x in items["small"]["entries"] if "Set" in x}
        stated = [x for key in ("constraints", "invariants", "inductive") for x in settings[key]["Seq"]]
        for model in ("small", "small_live"):
            hint, name = check.asserted(graph, model)
            added = hint["files"][0]["ast"]["items"][-1]["Model"]
            [entry] = added["entries"]
            assert (added["name"]["text"], added["base"]["text"]) == (name, model) and name not in graph["models"]
            assert entry["Set"]["key"]["text"] == "invariants" and entry["Set"]["value"]["kind"]["Seq"] == stated, model
            assert hint["files"][0]["ast"]["items"][:-1] == graph["files"][0]["ast"]["items"], model
        # A model that states no more than its invariants is asked as it is.
        plain = self.graph(SIMPLE)
        assert check.asserted(plain, "five") == (plain, "five")

    def symbolic(self) -> None:
        run, home = self.run, self.home
        # The rules of v1.0.1 applied to both corpus models here. Both are replayed in v1.1.
        assert run(SIMPLE, "five", "verified-full") == dict(
            status="verified-full", engine="induction", semantics="v1.1")
        # Its one property fails: the time can stop at 4. That needs no closure, and so no limit hides it.
        for limit in [(), ("--experimental-source-limit", "1")]:
            late = run(CLOCK, "mc", "refuted", *limit)
            assert late["failure"] == broken(6) and late["states"] == 2 and late["scope"]["omitted"] == []
            assert late["temporal"]["lasso"] == dict(
                states=[dict(hr=1, now=1, t=0), dict(hr=1, now=4, t=3)], back=None), late
        # A limit below the closure is no way back to the old statement.
        for limit in ("1", "722"):
            assert run(SIMPLE, "five", "verified-full", "--experimental-source-limit", limit) == dict(
                status="verified-full", engine="induction", semantics="v1.1")

        # A model that gets no attempt is told why.
        found = run(LOGS, "tail", "unverified", CONSENT, "--experimental-source-limit", "1")
        assert found["reason"].startswith(SKIPPED + "there is no rule for handlers, generic functions or imports"), found

        # Past the cap a proof by induction says so.
        eight = self.mutate("eight.spock", SIMPLE, EIGHT)
        assert run(eight, "five", "verified-full", cwd=home)["engine"] == "induction"
        small = run(STOCK, "conserved", "verified-full")
        assert small == dict(status="verified-full", engine="induction", semantics="v1.1",
                             inductive=dict(position=6, names=["conservation", "nonnegative"])), small

        # Non-vacuity. A mutant never keeps the conclusion of the original.
        weak = self.mutate("weak.spock", SIMPLE, WEAK)
        # Replay decides this one: its 723 states are safe, only the induction is lost.
        declared = self.finite(dict(graph=self.graph(weak, home), model="five", consent=False, limit=512, engine=PAST))
        assert declared["reason"].startswith("no symbolic certificate: "), declared
        # The proposer does not use what the source states, so the mutant has a proof from it.
        assert run(weak, "five", "verified-full", "--experimental-source-limit", "512", cwd=home)["engine"] == "induction"
        write = self.mutate("bad_write.spock", SIMPLE, BAD_WRITE)
        refuted = run(write, "five", "refuted", cwd=home)
        assert refuted["failure"] == {"predicateFalse": {"slot": 2}} and refuted["states"] == 2
        hour = run(self.mutate("bad_hour.spock", CLOCK, BAD_HOUR), "mc", "refuted", CONSENT, cwd=home)
        assert hour["failure"] == {"predicateFalse": {"slot": 0}} and hour["scope"] == CLOCK_SCOPE

    def shared_names(self) -> None:
        """A name shared by two declarations gets the engine's verdict or none."""
        names.write(self.home)
        for name in names.sources():
            source = f"names/{name}.spock"
            engine = subprocess.run([self.binary, "check", source, "--model", "shared"], cwd=self.home,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
            unsafe = b"invariant State::inv is violated" in engine.stdout
            assert unsafe == (name in names.UNSAFE) == (engine.returncode != 0), engine.stdout
            # v1.1 reads `types` by the expected type. The linker refuses the rest.
            if name in names.REFUSED and name != "types":
                refused = self.run(source, "shared", "unverified", CONSENT, cwd=self.home)
                assert refused["reason"].startswith("unsupported source: ")
            else:
                self.run(source, "shared", "refuted" if unsafe else "verified-full", cwd=self.home)

    def boundary(self) -> None:
        jobs = {}
        for name, source in [("one_proc", LOST), ("two_procs", LOST), ("unfair_parking", FAIR),
                             ("bounded_telemetry", FRAMES), ("unchecked_drift", FRAMES),
                             ("first_booking_wins", SEATS), ("booking_overwritten", SEATS)]:
            job, inputs = self.job(name, source, name)
            jobs[name] = job
            check.prove(self.lean, self.lib, job, inputs)
            check.inspect_job(self.lean, self.lib, job, inputs)
            log = (job / "Audit.log").read_text()
            print(name, log.strip(), flush=True)
            assert log.count("(0 banned)") == 2 and "legacy 0/0, search 0/0" in log
            module, gate = GATES[json.loads((job / "packet.json").read_text())["semantics"]]
            (job / "Gate.lean").write_text(f"import Verify\nimport {module}\n{gate}\n")
            check.compile_module(self.lean, self.lib, job, "Gate")
            count = r"Job.verified: \d+ constants .*"
            assert re.findall(count, (job / "Gate.log").read_text()) == re.findall(count, log)

        for attack, original, donor, files, edit, why in [
                ("altered", "two_procs", "two_procs", ["packet"], dict(failure=None), "evidence drift"),
                ("recounted", "two_procs", "two_procs", ["packet"], dict(states=4), "evidence drift"),
                ("crossed", "one_proc", "two_procs", ["packet", "cert"], {}, "type mismatch"),
                ("unshown", "two_procs", "two_procs", ["cert"], dict(states=[]), "type mismatch"),
                ("relabeled", "one_proc", "one_proc", ["packet"], dict(strategy="symbolic"), "evidence drift"),
                ("renamed", "one_proc", "one_proc", ["packet"], dict(semantics="v1.0.1"), "unknown semantics v1.0.1")]:
            job, inputs = self.job(attack, LOST, original)
            self.lend(jobs[donor], job)
            for name in files:
                data = json.loads((jobs[donor] / f"{name}.json").read_bytes())
                (job / f"{name}.json").write_text(json.dumps(dict(data, **edit), separators=(",", ":")))
            self.rejected(attack, "Audit failed", check.inspect_job, self.lean, self.lib, job, inputs)
            assert why in (job / "Audit.log").read_text().lower(), (job / "Audit.log").read_text()
            assert not (job / "audited.json").exists()

    def parts(self) -> None:
        """A divided search tree must cover every state. Slow states can divide even a small one."""
        source, model = FRAMES, "bounded_telemetry"

        def divided(name: str, **edit: list) -> tuple[Path, dict]:
            job, inputs = self.job(name, source, model)
            plan = json.loads((job / "plan.json").read_bytes())
            (job / "plan.json").write_text(json.dumps(dict(plan, ms=4 * check.PART_SECONDS / check.KERNEL_RATE)))
            cert = json.loads((job / "cert.json").read_bytes())
            (job / "cert.json").write_text(json.dumps(dict(cert, **edit)))
            return job, inputs

        job, inputs = divided("divided")
        states = json.loads((job / "cert.json").read_bytes())["states"]
        check.prove(self.lean, self.lib, job, inputs)
        assert len(list(job.glob("Part*.olean"))) == 2
        assert check.inspect_job(self.lean, self.lib, job, inputs)["status"] == "verified-full-constrained"
        # Without its last part the same certificate has no conclusion.
        verify = (job / "Verify.lean").read_text()
        (job / "Verify.lean").write_text(verify.replace("import Part1\n", ""))
        (job / "Verify.olean").unlink()
        self.rejected("missing part", "Verify failed", check.compile_module, self.lean, self.lib, job, "Verify")
        # A closure without its last state has an unmatched successor.
        job, inputs = divided("truncated", states=states[:-1])
        try:
            check.prove(self.lean, self.lib, job, inputs)
        except check.Refusal as error:
            assert re.fullmatch(r"(Subject|Part\d+) failed", str(error)), error
            print("truncated closure rejected:", error, flush=True)
        else:
            raise AssertionError("truncated closure")

    def cpu_budget(self) -> None:
        """A process that computes for too long ends, long before its elapsed time is up."""
        job = self.home / "jobs/spin"
        job.mkdir(parents=True)
        (job / "Spin.lean").write_text("import Lean\npartial def spin (n : Nat) : IO Unit := spin (n + 1)\n"
                                       "run_cmd spin 0\n")
        budget, check.JOB_SECONDS = check.JOB_SECONDS, 3
        try:
            check.compile_module(self.lean, self.lib, job, "Spin")
        except subprocess.TimeoutExpired as error:
            assert error.timeout == 3, error
            print("endless module stopped by its CPU budget", flush=True)
        else:
            raise AssertionError("endless module")
        finally:
            check.JOB_SECONDS = budget

    def cache(self) -> None:
        with (self.lib / "Canonical.olean").open("ab") as cached:
            cached.write(b"drift")
        assert self.run(LOST, "one_proc", "unverified")["reason"] == "stale cache"
        # A separate empty cache measures cold refutation too.
        assert self.run(LOST, "two_procs", "refuted", HOME=str(self.home / "cold-refutation"))["states"] == 5
        assert not list(self.home.rglob("verified.json"))

    @classmethod
    def groups(cls) -> tuple[list[Group], list[Group]]:
        """Unbound so the hosted planner needs neither the compiler nor a cache."""
        exercise = cls
        groups = [exercise.hints, exercise.boundary, exercise.constraints, exercise.engine_refusals,
                  exercise.engine_traces, exercise.symbolic, exercise.outcomes, exercise.sources,
                  exercise.shared_names, exercise.parts,
                  exercise.steps, exercise.step_traces, exercise.step_boundary, exercise.step_slices,
                  exercise.maps, exercise.map_sources, exercise.map_traces, exercise.map_boundary, exercise.map_slices,
                  exercise.slots, exercise.held_slots, exercise.spans, exercise.held_spans, exercise.induction,
                  exercise.collisions, exercise.symbolic_boundary, exercise.symbolic_steps, exercise.defaults, exercise.state_sets,
                  exercise.constrained_sets, exercise.cap, exercise.large_closure, exercise.handlers, exercise.assumptions,
                  exercise.generics, exercise.composed, exercise.fair, exercise.fair_boundary, exercise.fair_corpus,
                  exercise.symbolic_maps, exercise.floats, exercise.temporal, exercise.temporal_receipts,
                  exercise.temporal_boundary, exercise.temporal_slices, exercise.loop_steps, exercise.temporal_suffixes,
                  exercise.past, exercise.past_receipts,
                  exercise.branching, exercise.branching_receipts, exercise.branching_boundary,
                  exercise.chances, exercise.chances_receipts, exercise.chances_boundary,
                  exercise.past_boundary, exercise.confined, exercise.confined_receipts, exercise.confined_boundary,
                  exercise.limits, exercise.dispatch, exercise.imported, exercise.behaving, exercise.orbits, exercise.rankings,
                  exercise.omissions, exercise.ghosts]
        # Groups share only the sealed library, the statement pins and the budgets. The last ones change those.
        last = [exercise.forged_receipts, exercise.writers, exercise.cpu_budget, exercise.cache]
        for path in files(EXERCISES, ".py"):
            name = path.stem
            if not re.fullmatch(r"[a-z][a-z0-9_]*", name):
                raise ValueError(f"invalid exercise name: {path}")
            try:
                group = runpy.run_path(str(path)).get(name)
            except SystemExit as error:
                raise ValueError(f"exercise exited while loading {path}") from error
            if (not inspect.isfunction(group) or group.__name__ != name or inspect.iscoroutinefunction(group)
                    or inspect.isgeneratorfunction(group) or inspect.isasyncgenfunction(group)):
                raise ValueError(f"expected def {name}(exercise) in {path}")
            inspect.signature(group).bind(None)
            groups.append(group)
        require_unique(g.__name__ for g in [*groups, *last])
        return groups, last


def main(binary: Path, dump: Path, names: list[str]) -> None:
    groups, last = Exercise.groups()
    os.environ.setdefault("ELAN_HOME", str(Path.home() / ".elan"))
    os.environ["PATH"] = str(Path(sys.executable).parent) + os.pathsep + os.environ["PATH"]
    with tempfile.TemporaryDirectory() as tmp:
        os.environ["HOME"] = tmp
        exercise = Exercise(binary, dump, Path(tmp))
        if names:
            known = {g.__name__: g for g in [*groups, *last]}
            groups, last = [known[n] for n in names if known[n] in groups], [known[n] for n in names if known[n] in last]
        def whole(group: Group) -> None:
            group(exercise)
            print("group passed:", group.__name__, flush=True)

        with ThreadPoolExecutor(limited(5)) as pool:
            for group in [pool.submit(whole, g) for g in groups]:
                group.result()
        for group in last:
            whole(group)
    print("all controls passed" if not names else f"passed: {' '.join(names)}")


if __name__ == "__main__":
    if not __debug__:
        sys.exit("exercise requires assertions")
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), sys.argv[3:])
