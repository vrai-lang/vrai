"""Private /3 type and custody examples. No search, classifier, kernel or issuance.

At b36733e5b search.rs:31-38,73-75 suppresses the cover for an unlisted
enabled model before search. observe.rs:124-128 then expects an empty cover.
A post-search tag alone cannot restore exit-0 evidence. The installed design
needs a sealed Lean decision before launching the child, retained through both
reads. The classifier answers, installed pins and #608 results below are fixtures.
"""
from collections.abc import Callable
from dataclasses import asdict, dataclass, field, replace
from enum import Enum, auto
import json
import unittest

from matrix import (
    Closure, Deadlock, Exchange, Invariant, Issuer, Layout, Mismatch, Profile,
    Reserved, Result, Retained, Route, Site, compare, digest, reader, require,
)
from test_matrix import archive, encode, reseal, restage


class Decision(Enum):
    """Fixture for a sealed Lean answer. No grammar or resource rules here."""
    B0 = auto()
    B1 = auto()
    GRAMMAR_EXCLUSION = auto()
    LIMIT = auto()


@dataclass(frozen=True)
class Inputs:
    graph: bytes
    invocation: bytes
    installation: str
    limits: str
    model: str
    nonce: str
    reserve_b1: bool = False
    halt_graph: str | None = None


@dataclass(frozen=True)
class Observation:
    # The program and its observed digest enter only after the child exits.
    retained_program: bytes
    executed_ir: str
    model: str
    nonce: str
    enabled: bool
    continuation_free: bool
    exit: int
    result: Result
    cover_size: int
    no_cover_env: bool = False


@dataclass(frozen=True)
class Preflight:
    """Parent-retained fixture, never decoded from the proposed packet."""
    inputs: Inputs
    decision: Decision | None
    enabled: bool
    layout: Layout | None = None
    needs_cover: bool = field(init=False)
    sealed_halt: bool = field(init=False)

    @classmethod
    def prepare(cls, inputs: Inputs, classifier: Callable[[bytes, str, bytes],
                tuple[Decision | None, bool, Layout | None]]) -> "Preflight":
        # The installation and its limits pin the classifier itself.
        return cls(inputs, *classifier(inputs.graph, inputs.model, inputs.invocation))

    def __post_init__(self) -> None:
        if self.decision is None or self.decision is Decision.LIMIT:
            raise Mismatch("no positive classifier decision")
        pinned = (self.decision is Decision.GRAMMAR_EXCLUSION and self.enabled
                  and self.inputs.model == "halt" and digest(self.inputs.graph) == self.inputs.halt_graph)
        object.__setattr__(self, "sealed_halt", pinned)
        if self.decision is Decision.B1:
            cover = self.inputs.reserve_b1 and self.enabled and self.layout is not None
        else:
            # Unlisted models only. The reviewed handshake still stops at #608.
            cover = not self.enabled or pinned
        object.__setattr__(self, "needs_cover", cover)

    def bind(self, retained: Inputs, observed: Observation) -> Route:
        require(self.inputs == retained, "stale preflight")
        require(observed.no_cover_env == (not self.needs_cover), "capture environment")
        if not self.needs_cover:
            require(observed.cover_size == 0, "unexpected cover")
            raise Mismatch("missing cover plan")
        require(observed.executed_ir == digest(observed.retained_program)
                and observed.model == retained.model and observed.nonce == retained.nonce
                and observed.enabled == self.enabled, "execution differs")
        require(observed.continuation_free, "#608")
        outcome = observed.result
        if isinstance(outcome, Closure):
            require(observed.exit == 0 and observed.cover_size == outcome.entries > 0, "missing cover")
        else:
            require(observed.exit == (11 if isinstance(outcome, Deadlock) else 12)
                    and not observed.cover_size and outcome.traceStates > 0, "wrong replay")
        issuer: Issuer | Reserved
        if isinstance(outcome, Deadlock):
            require(self.sealed_halt, "unsealed halt")
            issuer = Issuer.DEADLOCK
        elif self.decision is Decision.B1:
            issuer = Reserved.B1
        elif self.decision is Decision.B0:
            issuer = Issuer.SOURCE
        else:
            require(self.decision is Decision.GRAMMAR_EXCLUSION and not self.enabled,
                    "no recording route")
            issuer = Issuer.RECORDING
        return Route(Profile.COMBINED, issuer, outcome, self.layout)


# Ordered declaration sites [stable, limit, stable]. Two generated range
# checks share one predicate, independent of the number of named requests.
STABLE = Site("Meter::stable", "probe.spock", 20, 40)
LIMIT = Site("Meter::limit", "probe.spock", 42, 66)
LAYOUT = Layout((("x", "y"),), (STABLE, LIMIT, STABLE))
SAFE = Closure(3)
BAD = Invariant(LIMIT.name, 1, 2, 5)
CHECKS = ["initialization", "type_checks", "deadlock"]


def canonical(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(",", ":")).encode()


def sample(outcome: Closure | Invariant) -> tuple[Preflight, Observation, Retained, Exchange]:
    # Reuse serialized domain shapes. These synthetic inputs are not
    # the archived executions, which contain binds and remain withheld.
    body = json.loads(archive("one_proc" if isinstance(outcome, Closure) else "two_procs"))
    program = body["program"]
    for action in program["actions"]:
        action["body"] = "Stop"
    program["model"].update(deadlock=True, name="probe", invariants=[0, 1, 0])
    program["files"] = ["probe.spock"]
    inventory = dict(model="probe", invariant=[s.name for s in LAYOUT.sites])
    graph = dict(entry="probe.spock", root=".", models=["probe"], files=[dict(path="probe.spock")],
                 lowered={"probe": None}, inventory=[inventory])
    body["graph"] = graph
    ident = body["requested"]
    ident.update(entry=graph["entry"], model="probe", run=digest(b"fixture invocation"),
                 graph=digest(canonical(graph)))
    body["observed"] = ident.copy()
    if isinstance(outcome, Invariant):
        body.update(origin=ident.copy(), name=outcome.name)
    requests = []
    for i, site in enumerate(LAYOUT.sites):
        request = json.loads(encode(body["requests"][0]))
        key = request["key"]
        key.update(name=site.name, occurrence=i)
        key["model"]["entry"] = site.file
        key["model"]["binding"]["model"] = "probe"
        key["origin"]["setting"] = dict(position=i, site=dict(file=site.file, lo=site.lo, hi=site.hi))
        requests.append(request)
    body.update(requests=requests, mandatory=CHECKS)
    inputs = Inputs(canonical(graph), canonical(body["options"]), "sealed-profile",
                    "installed-limits", "probe", ident["run"], True)
    ticket = Preflight.prepare(inputs, lambda *_: (Decision.B1, True, LAYOUT))
    ir = canonical(program)
    observed = Observation(ir, digest(ir), inputs.model, inputs.nonce, True, True,
                           body["exit"], outcome, len(body["cover"]), not ticket.needs_cover)
    route = ticket.bind(inputs, observed)
    packet = encode(dict(body, schema=route.packet_schema, contract=route.issuer))
    parent = Retained(route, inputs.model, inputs.nonce, packet)
    reply = encode(dict(schema=route.claim_schema, contract=route.issuer, input=digest(packet),
                        model=inputs.model, run=inputs.nonce, result=asdict(outcome)))
    return ticket, observed, parent, Exchange(packet, reply, digest(reply), route.issuer)


class Reservation(unittest.TestCase):
    def test_one_source_only_decision_for_environment_and_observation(self) -> None:
        original, observed, parent, _ = sample(SAFE)
        packet = json.loads(parent.packet)
        calls = []

        def selector(graph: bytes, model: str, invocation: bytes) -> tuple[Decision, bool, Layout]:
            calls.append((graph, model, invocation))
            return Decision.B1, True, LAYOUT

        ticket = Preflight.prepare(original.inputs, selector)
        self.assertEqual(ticket.needs_cover, not observed.no_cover_env)
        self.assertEqual(ticket.bind(original.inputs, observed), parent.route)
        reversed_graph = dict(reversed(packet["graph"].items()))
        self.assertEqual(calls, [(canonical(reversed_graph), parent.model, canonical(packet["options"]))])
        self.assertEqual(digest(calls[0][0]), packet["requested"]["graph"])

    def test_environment_and_rows_cannot_override_frozen_plan(self) -> None:
        ticket, observed, _, _ = sample(SAFE)
        with self.assertRaisesRegex(Mismatch, "capture environment"):
            ticket.bind(ticket.inputs, replace(observed, no_cover_env=True))
        unlisted = replace(ticket, inputs=replace(ticket.inputs, reserve_b1=False))
        with self.assertRaisesRegex(Mismatch, "capture environment"):
            unlisted.bind(unlisted.inputs, replace(observed, cover_size=0))
        with self.assertRaisesRegex(Mismatch, "unexpected cover"):
            unlisted.bind(unlisted.inputs, replace(observed, no_cover_env=True))
        with self.assertRaisesRegex(Mismatch, "execution differs"):
            ticket.bind(ticket.inputs, replace(observed, retained_program=b"stale", continuation_free=False))

    def test_both_enabled_outcomes_share_one_pair(self) -> None:
        for result in (SAFE, BAD):
            ticket, observed, parent, wire = sample(result)
            self.assertTrue(ticket.needs_cover)
            self.assertEqual(observed.exit, 0 if result == SAFE else 12)
            compare(parent, wire)
            packet, reply = json.loads(wire.packet), json.loads(wire.reply)
            self.assertEqual(packet["schema"], "vrai.rust-search/3")
            self.assertEqual(reply["schema"], "vrai.rust-search-claim/3")
            self.assertEqual(packet["contract"], "vrai.b1-source/1")
            self.assertEqual(packet["contract"], reply["contract"])
            self.assertEqual(packet["mandatory"], CHECKS)
            for check in CHECKS:
                with self.assertRaisesRegex(Mismatch, "packet shape"):
                    compare(parent, restage(wire, mandatory=[c for c in CHECKS if c != check]))
            for key in ("packet", "reply"):
                with self.assertRaisesRegex(Mismatch, "shape"):
                    compare(parent, (restage if key == "packet" else reseal)(wire, contract=None))

    def test_preflight_required_before_safety_can_be_staged(self) -> None:
        ticket, observed, _, _ = sample(SAFE)
        with self.assertRaisesRegex(Mismatch, "missing cover"):
            ticket.bind(ticket.inputs, replace(observed, cover_size=0))
        off = replace(ticket, inputs=replace(ticket.inputs, reserve_b1=False))
        self.assertFalse(off.needs_cover)
        with self.assertRaisesRegex(Mismatch, "missing cover plan"):
            off.bind(off.inputs, replace(observed, no_cover_env=True, cover_size=0))
        with self.assertRaisesRegex(Mismatch, "stale preflight"):
            off.bind(ticket.inputs, observed)
        for profile in (Profile.MAIN, Profile.FROZEN):
            with self.assertRaisesRegex(ValueError, "reservation"):
                Route(profile, Reserved.B1, SAFE, LAYOUT)

    def test_executed_ir_and_preflight_must_still_agree(self) -> None:
        ticket, observed, _, _ = sample(BAD)
        for key in ("graph", "invocation", "installation", "limits", "model", "nonce"):
            with self.subTest(field=key), self.assertRaisesRegex(Mismatch, "stale preflight"):
                ticket.bind(replace(ticket.inputs, **{key: "stale"}), observed)
        for key in ("executed_ir", "nonce", "model", "enabled"):
            with self.subTest(field=key), self.assertRaisesRegex(Mismatch, "execution differs"):
                ticket.bind(ticket.inputs, replace(observed, **{key: False if key == "enabled" else "stale"}))
        with self.assertRaisesRegex(Mismatch, "wrong replay"):
            ticket.bind(ticket.inputs, replace(observed, exit=0))

    def test_issuer_agreement_does_not_assign_a_route(self) -> None:
        _, _, parent, wire = sample(SAFE)
        wrong = Issuer.RECORDING
        crossed = restage(replace(reseal(wire, contract=wrong), process_issuer=wrong), contract=wrong)
        packet, reply = json.loads(crossed.packet), json.loads(crossed.reply)
        schemas = reader(parent.route)
        self.assertTrue(schemas[0].is_valid(packet) and schemas[1].is_valid(reply))
        self.assertEqual(packet["contract"], reply["contract"])
        self.assertEqual(reply["contract"], crossed.process_issuer)
        self.assertEqual(reply["input"], digest(crossed.packet))
        self.assertEqual(digest(crossed.reply), crossed.process_hash)
        with self.assertRaisesRegex(Mismatch, "packet contract"):
            compare(parent, crossed)

    def test_policy_swap_and_retagged_exit_11(self) -> None:
        for outcome in (SAFE, BAD):
            ticket, observation, parent, wire = sample(outcome)
            program = json.loads(wire.packet)["program"]
            program["model"]["deadlock"] = False
            for mandatory in (CHECKS, CHECKS[:2]):
                with self.assertRaisesRegex(Mismatch, "packet shape"):
                    compare(parent, restage(wire, program=program, mandatory=mandatory))
            with self.assertRaisesRegex(Mismatch, "stale preflight"):
                ticket.bind(replace(ticket.inputs, invocation=b"swapped policy"), observation)
        ticket, observed, parent, wire = sample(BAD)
        blocked = replace(observed, exit=11, result=Deadlock(5))
        attempts: list[Issuer | Reserved] = []

        def dispatch(plan: Preflight, observation: Observation) -> None:
            attempts.append(plan.bind(plan.inputs, observation).issuer)

        with self.assertRaisesRegex(Mismatch, "unsealed halt"):
            dispatch(ticket, blocked)
        with self.assertRaisesRegex(Mismatch, "packet shape"):
            compare(parent, restage(wire, kind="deadlock", exit=11, name=""))
        with self.assertRaisesRegex(Mismatch, "result"):
            compare(parent, reseal(wire, result=asdict(blocked.result)))
        halt = replace(ticket.inputs, model="halt", graph=b"sealed halt graph", reserve_b1=False)
        blocked = replace(blocked, model="halt")
        for key in (halt, replace(halt, halt_graph="another graph")):
            with self.assertRaisesRegex(Mismatch, "missing cover plan"):
                dispatch(Preflight(key, Decision.GRAMMAR_EXCLUSION, True), replace(blocked, no_cover_env=True))
        self.assertEqual(attempts, [])
        sealed = replace(halt, halt_graph=digest(b"sealed halt graph"))
        dispatch(Preflight(sealed, Decision.GRAMMAR_EXCLUSION, True), blocked)
        self.assertEqual(attempts, [Issuer.DEADLOCK])

    def test_second_read_rechecks_capture_and_module_assignment(self) -> None:
        ticket, observed, parent, wire = sample(BAD)
        compare(parent, wire)

        def reread(module: Issuer | Reserved, second: Exchange) -> None:
            # Required kernel comparison, illustrated with a second independently
            # supplied classifier answer. No authority from either wire tag.
            body = json.loads(second.packet)
            source = (canonical(body["graph"]), body["requested"]["model"], canonical(body["options"]))
            key = (ticket.inputs.graph, ticket.inputs.model, ticket.inputs.invocation)
            require(source == key, "kernel source")
            require(canonical(body["program"]) == observed.retained_program, "kernel program")
            # Fixture for a separately pinned Lean classification over the reread.
            answer = {key: (Decision.B1, True, LAYOUT)}[source]
            recomputed = Preflight(ticket.inputs, *answer).bind(ticket.inputs, observed)
            require(recomputed == parent.route and recomputed.issuer is module, "module pin")
            compare(parent, second)

        reread(Reserved.B1, wire)
        with self.assertRaisesRegex(Mismatch, "module pin"):
            reread(Issuer.SOURCE, wire)
        with self.assertRaisesRegex(Mismatch, "kernel source"):
            reread(Reserved.B1, restage(wire, graph=dict(json.loads(wire.packet)["graph"], entry="alien")))
        with self.assertRaisesRegex(Mismatch, "retained packet"):
            reread(Reserved.B1, restage(wire, capture=digest(b"another capture")))
        with self.assertRaisesRegex(Mismatch, "result"):
            reread(Reserved.B1, reseal(wire, result=asdict(SAFE)))

    def test_repeated_sites_and_checked_prefix(self) -> None:
        ticket, observed, parent, wire = sample(BAD)
        for delta, groups in [(0, ()), (1, (("x", "y"),))]:
            plan = replace(ticket, layout=replace(LAYOUT, predicates=groups))
            correct = replace(BAD, slot=delta + 1)
            self.assertEqual(plan.bind(ticket.inputs, replace(observed, result=correct)).result, correct)
            for slot in {0, 1, 2, 3} - {correct.slot}:
                with self.assertRaisesRegex(ValueError, "physical slot"):
                    plan.bind(ticket.inputs, replace(observed, result=replace(BAD, slot=slot)))
        requests = json.loads(wire.packet)["requests"]
        for change in (requests[:2], list(reversed(requests))):
            with self.assertRaisesRegex(Mismatch, "request count|request site"):
                compare(parent, restage(wire, requests=change))
        for changed in (replace(BAD, occurrence=0), replace(BAD, slot=1)):
            with self.assertRaisesRegex(Mismatch, "result"):
                compare(parent, reseal(wire, result=asdict(changed)))

    def test_no_recording_on_exhaustion_ambiguity_or_bind(self) -> None:
        ticket, observed, _, _ = sample(SAFE)
        disabled = replace(ticket.inputs, reserve_b1=False)
        plain = replace(observed, enabled=False)
        for decision in (Decision.LIMIT, None):
            with self.assertRaisesRegex(Mismatch, "no positive classifier decision"):
                Preflight(disabled, decision, False)
        for decision, expected in [(Decision.B0, Issuer.SOURCE),
                                   (Decision.GRAMMAR_EXCLUSION, Issuer.RECORDING)]:
            plan = Preflight(disabled, decision, False)
            self.assertIs(plan.bind(disabled, plain).issuer, expected)
            with self.assertRaisesRegex(Mismatch, "#608"):
                plan.bind(disabled, replace(plain, continuation_free=False))
        with self.assertRaisesRegex(Mismatch, "#608"):
            ticket.bind(ticket.inputs, replace(observed, continuation_free=False))
