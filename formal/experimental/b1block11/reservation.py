"""Test the shared matrix with real observations and fixture transport metadata.

The only child is an ordinary VM search. No strict dispatch or receipt.
"""
from dataclasses import asdict, dataclass, field, replace
import json
from pathlib import Path
import subprocess
import sys
from unittest import TestCase

from observations import capture
from matrix import (
    Closure, Deadlock, Exchange, Invariant, Issuer, Layout, Mismatch, Reserved, Retained, Site,
    compare, digest, require,
)
from test_matrix import encode, reseal, restage
from test_reservation import CHECKS, Decision, Inputs, Observation, Preflight

test = TestCase()


# Independently pinned by search/checker.rs at 06c4181fd. The halt control
# is synthetic and does not reuse a B1 graph as a deadlock credential.
HALT = "04c854c50fc54ac70ed7711118fe5342227097e23e703e29516217c8eda63e00"
NO_COVER = "VRAI_CAPTURE_NO_COVER"


@dataclass(frozen=True)
class Frozen(Preflight):
    """Memoize the pinned fixture's decision before launch, including for bind."""
    cover: bool = field(init=False)

    def __post_init__(self) -> None:
        object.__setattr__(self, "cover", super().needs_cover())

    def needs_cover(self) -> bool:
        return self.cover

    def check_env(self, env: dict[str, str]) -> None:
        require((NO_COVER not in env if self.cover else env.get(NO_COVER) == "1"),
                "cover environment differs")


def value_digest(value: object) -> str:
    """Deterministic fixture digest for decoded Values. Keep envelope bytes exact."""
    return digest(json.dumps(value, sort_keys=True, separators=(",", ":"),
                             ensure_ascii=False, allow_nan=False).encode())


def plan(path: Path, nonce: str) -> tuple[Frozen, dict]:
    """Load the test parent once. The independent IR stays on this side."""
    layout = json.loads((path / "layout.json").read_text())
    source, data = layout["source"], layout["hint"]
    test.assertEqual(set(source), {"graph", "model", "options"})
    test.assertEqual(set(data), {"requests", "bounds", "slots", "delta", "enabled"})
    graph = source["graph"]
    (row,) = json.loads((path / "validated.json").read_text())["rows"]
    ir = json.loads(row["ir"])
    test.assertTrue(data["enabled"])
    test.assertEqual(source["model"], ir["model"]["name"])
    groups = (tuple(data["bounds"]),) if data["bounds"] else ()
    keys = [q["key"] for q in data["requests"]]
    names = [k["name"] for k in keys]
    test.assertEqual(names, [ir["fns"][i]["name"] for i in ir["model"]["invariants"]])
    test.assertEqual(graph["inventory"], [dict(
        model=ir["model"]["name"], invariant=names, step_property=[],
        temporal=[], refinement=[], fairness=0)])
    sites = tuple(Site(k["name"], **k["origin"]["setting"]["site"]) for k in keys)
    test.assertEqual(len(groups), data["delta"])
    test.assertEqual(data["slots"], [data["delta"] + i for i in range(len(keys))])
    inputs = Inputs(value_digest(graph), value_digest(source["options"]),
                    "fixture-install", "fixture-limits", value_digest(ir),
                    ir["model"]["name"], nonce, data["enabled"], reserve_b1=True)
    return Frozen(inputs, Decision.B1, Layout(groups, sites)), layout


def once(path: Path, install: Path, ticket: Frozen, env: dict[str, str]) -> None:
    """Reserve room before search. Leave a marker even if the child fails."""
    ticket.check_env(env)
    test.assertTrue(ticket.cover)
    model = ticket.inputs.model
    (entry,) = (path / "root").glob("*.spock")
    with (path / "started").open("x") as mark:
        mark.write(ticket.inputs.nonce)
    child = subprocess.run(
        [install / "spock", "check", entry.name, "--root", ".", "--model", model,
         "--workers", "1", "--local", "--no-config", "--no-cache", "--no-gpu",
         "--ignore-expect", "--json"], cwd=entry.parent, capture_output=True,
        env=env, timeout=15)
    (path / "vm.log").write_bytes(child.stderr)
    (path / "result.json").write_bytes(child.stdout)
    (path / "exit").write_text(str(child.returncode))
    test.assertEqual(child.returncode, 0, child.stderr[-400:])


def withheld(ticket: Frozen, observed: Observation) -> None:
    """Count provider boundaries reached by the matrix. No live provider."""
    attempts = []

    def attempt(frozen: Frozen, sample: Observation) -> None:
        attempts.append(frozen.bind(frozen.inputs, sample).issuer)

    with test.assertRaisesRegex(ValueError, "wrong failure contract"):
        attempt(ticket, observed)
    with test.assertRaisesRegex(Mismatch, "#608"):
        attempt(ticket, replace(observed, continuation_free=False))
    test.assertEqual(attempts, [])

    # Separate halt fixture with an independently pinned graph. Neither the
    # name nor the exit status of an unpinned input can enable this route.
    inputs = Inputs(HALT, digest(b"halt invocation"), "fixture-halt-install", "fixture-limits",
                    digest(b"halt lowering"), "halt", digest(b"halt nonce"), True, halt_graph=HALT)
    blocked = Observation(inputs.validated_ir, "halt", inputs.nonce, True, True, 11, Deadlock(2), 0)
    for unsealed in (replace(inputs, halt_graph=None), replace(inputs, graph=ticket.inputs.graph),
                     replace(inputs, model="probe")):
        with test.assertRaisesRegex(Mismatch, "unsealed halt"):
            attempt(Frozen(unsealed, Decision.HALT_REPLAY), blocked)
    test.assertEqual(attempts, [])
    attempt(Frozen(inputs, Decision.HALT_REPLAY), blocked)
    test.assertEqual(attempts, [Issuer.DEADLOCK])


def exercise(path: Path, run: str, code: int, install: Path | None = None) -> None:
    # Short labels on earlier runs are diagnostic. Their digests stand in
    # for sealed parent nonces only in the compatibility matrix.
    nonce = run if code == 0 else digest(run.encode())
    ticket, layout = plan(path, nonce)
    data, graph = layout["hint"], layout["source"]["graph"]
    env = dict(capture.ENV, VRAI_CAPTURE=run)
    ticket.check_env(env)
    with test.assertRaisesRegex(Mismatch, "cover environment"):
        ticket.check_env({**env, NO_COVER: "1"})
    if install is not None:
        once(path, install, ticket, env)
    if code == 0:
        test.assertEqual((path / "started").read_text(), run)
        test.assertEqual(int((path / "exit").read_text()), code)
    log = (path / "vm.log").read_bytes()
    events, cover = {}, []
    for line in log.splitlines():
        if line.startswith(b"#273 "):
            _, label, raw = line.decode().split(" ", 2)
            if label == "row":
                cover.append(json.loads(raw))
            elif label in ("input", "execution", "ir", "result"):
                test.assertNotIn(label, events)
                events[label] = json.loads(raw)
    public = json.loads((path / "result.json").read_text())
    ir, vm = events["execution"]["program"], events["result"]
    test.assertEqual(ir, events["ir"])
    test.assertEqual(value_digest(ir), ticket.inputs.validated_ir)
    test.assertTrue(events["execution"]["check"])
    test.assertEqual(events["execution"]["backend"], "Vm")
    test.assertEqual(events["execution"]["run"], run)
    test.assertEqual(vm["run"], run)
    test.assertEqual(vm["model"], ir["model"]["name"])
    test.assertEqual(vm["files"], ir["files"])
    test.assertEqual(vm["files"], [graph["entry"]])
    test.assertEqual(vm["settings"], dict(
        backend="Vm", workers=1, cache=False, coi=False, gpu=False, por=False, progress=False,
        expected_distinct=None, max_distinct=None, max_memory_bytes=None))
    source = (path / "root" / graph["entry"]).read_bytes()
    test.assertEqual(events["input"]["source"].encode(), source)
    test.assertEqual(vm["report"]["distinct"], public["distinct"])
    test.assertEqual(vm["report"]["unchecked"], [])
    test.assertEqual(public["unchecked"], [])
    test.assertFalse(vm["cached"])
    rows = []
    if code == 0:
        test.assertEqual(public["outcome"]["kind"], "ok")
        test.assertEqual(vm["report"]["outcome"], "Ok")
        test.assertEqual(public["distinct"], 3)
        test.assertEqual(cover, [{"Struct": [ir["state"], [{"Int": i}, {"Int": i}]]} for i in range(3)])
        result = Closure(public["distinct"])
    elif code == 11:
        test.assertEqual(public["outcome"], {"kind": "deadlock"})
        trace = vm["report"]["outcome"]["Deadlock"]["trace"]
        test.assertEqual(len(trace), 2)
        test.assertEqual(cover, [])
        result = Deadlock(len(trace))
    else:
        result = Invariant(**json.loads((path / "diagnosis.json").read_text()))
        test.assertEqual(public["outcome"], {"kind": "invariant", "name": result.name})
        violation = vm["report"]["outcome"]["InvariantViolated"]
        test.assertEqual(violation["name"], result.name)
        trace = violation["trace"]
        rows = [{"Struct": [ir["state"], v["fields"]]} for v in trace]
        test.assertEqual(rows, json.loads((path / "rows.json").read_text())["rows"])
        test.assertEqual(len(rows), result.traceStates)
    observed = Observation(value_digest(ir), vm["model"], nonce, ir["model"]["deadlock"],
                           not vm["continuation"], code, result, len(cover))
    if isinstance(result, Deadlock):
        withheld(ticket, observed)
        print(run, code, "B1 withheld, zero attempts. Only pinned halt reached the test boundary")
        return
    route = ticket.bind(ticket.inputs, observed)
    test.assertIs(route.issuer, Reserved.B1)
    model = observed.model
    ident = dict(entry=graph["entry"], model=model, bindings=digest(encode(ir["consts"])),
                 sources=digest(source), graph=ticket.inputs.graph, settings=digest(encode(vm["settings"])),
                 tools=digest(b"fixture-install"), run=nonce)
    # Instantiate the pinned matrix's single envelope pair. Use Lean's
    # ordered keys and the captured VM rows. No serialization into a driver.
    packet = encode(dict(schema=route.packet_schema, contract=route.issuer,
                         requested=ident, observed=ident, options=layout["source"]["options"], graph=graph,
                         program=ir, settings=vm["settings"], requests=data["requests"],
                         mandatory=CHECKS, capture=digest(log), cached=vm["cached"],
                         unchecked=public["unchecked"], distinct=public["distinct"], exit=code,
                         kind=public["outcome"]["kind"], cover=cover, rows=rows,
                         name=public["outcome"].get("name", ""), origin=ident if rows else None))
    reply = encode(dict(schema=route.claim_schema, contract=route.issuer, input=digest(packet),
                        model=model, run=nonce, result=asdict(result)))
    parent = Retained(route, model, nonce, packet)
    wire = Exchange(packet, reply, digest(reply), route.issuer)
    compare(parent, wire)
    test.assertEqual(json.loads(packet)["schema"], "vrai.rust-search/3")
    test.assertEqual(json.loads(reply)["schema"], "vrai.rust-search-claim/3")
    test.assertEqual(json.loads(packet)["contract"], "vrai.b1-source/1")
    test.assertEqual(json.loads(reply)["contract"], "vrai.b1-source/1")
    wrong = Issuer.RECORDING
    crossed = restage(replace(reseal(wire, contract=wrong), process_issuer=wrong), contract=wrong)
    test.assertEqual(json.loads(crossed.packet)["contract"], crossed.process_issuer)
    test.assertEqual(json.loads(crossed.reply)["contract"], crossed.process_issuer)
    with test.assertRaisesRegex(Mismatch, "packet contract" if code == 0 else "packet shape"):
        compare(parent, crossed)
    for key in ("graph", "invocation", "installation", "limits", "validated_ir", "nonce"):
        with test.assertRaisesRegex(Mismatch, "stale preflight"):
            ticket.bind(replace(ticket.inputs, **{key: digest(b"stale")}), observed)
    for altered in (replace(observed, executed_ir=digest(b"foreign")),
                    replace(observed, enabled=False), replace(observed, model="other"),
                    replace(observed, nonce=digest(b"other run"))):
        with test.assertRaisesRegex(Mismatch, "execution differs"):
            ticket.bind(ticket.inputs, altered)
    with test.assertRaisesRegex(Mismatch, "missing cover" if code == 0 else "wrong replay"):
        ticket.bind(ticket.inputs, replace(observed, exit=12 if code == 0 else 0))
    with test.assertRaisesRegex(Mismatch, "#608"):
        ticket.bind(ticket.inputs, replace(observed, continuation_free=False))
    disabled = dict(ir, model=dict(ir["model"], deadlock=False))
    with test.assertRaisesRegex(Mismatch, "packet shape"):
        compare(parent, restage(wire, program=disabled))
    if isinstance(result, Closure):
        off = replace(ticket, inputs=replace(ticket.inputs, reserve_b1=False))
        test.assertFalse(off.cover)
        with test.assertRaisesRegex(Mismatch, "cover environment"):
            off.check_env(env)
        with test.assertRaisesRegex(Mismatch, "missing cover plan"):
            off.bind(off.inputs, observed)
        with test.assertRaisesRegex(Mismatch, "missing cover"):
            ticket.bind(ticket.inputs, replace(observed, cover_size=0))
    else:
        with test.assertRaisesRegex(ValueError, "physical slot"):
            ticket.bind(ticket.inputs, replace(observed, result=replace(result, slot=result.slot + 1)))
    if len(data["requests"]) == 3:
        test.assertEqual(ticket.layout.sites[0], ticket.layout.sites[2])
        with test.assertRaisesRegex(Mismatch, "request site"):
            compare(parent, restage(wire, requests=data["requests"][::-1]))
    # Save the matrix's exact packet for a separate kernel input test.
    # It is never an input to classification before the search.
    fixture = path / "matrix-packet.json"
    if fixture.exists():
        test.assertEqual(fixture.read_bytes(), parent.packet)
    else:
        with fixture.open("xb") as out:
            out.write(parent.packet)
    print(model, code, result, "ordered slots", data["slots"], "controls passed")


if __name__ == "__main__":
    captures, install = (Path(x).resolve() for x in sys.argv[2:])
    safe = captures / "orbit"
    label = digest(b"one ordinary orbit observation")
    test.assertIn(sys.argv[1], ("check", "observe"))
    exercise(safe, label, 0, install if sys.argv[1] == "observe" else None)
    for prior in ("front", "die_hard", "stuck"):
        exercise(captures / prior, prior, 11 if prior == "stuck" else 12)
