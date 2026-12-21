"""Test the shared matrix with real observations and fixture transport metadata.

The only child is an ordinary VM search. No strict dispatch or receipt.
"""
from dataclasses import asdict, replace
import json
from pathlib import Path
import subprocess
import sys
from unittest import TestCase

from observations import capture
from matrix import (
    Closure, Exchange, Invariant, Issuer, Layout, Mismatch, Reserved, Retained, Site, compare, digest,
)
from test_matrix import encode, reseal, restage
from test_reservation import CHECKS, Decision, Inputs, Observation, Preflight

test = TestCase()


def plan(path: Path, nonce: str) -> Preflight:
    """Project only a positive Lean result into integration's test types."""
    data = json.loads((path / "layout.json").read_text())
    graph, ir = data["graph"], data["program"]
    test.assertEqual(graph, json.loads((path / "graph.json").read_text()))
    test.assertEqual(ir, json.loads(json.loads((path / "validated.json").read_text())["rows"][0]["ir"]))
    test.assertTrue(data["enabled"] and data["continuationFree"])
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
    inputs = Inputs(digest(encode(graph)), digest(encode(data["options"])),
                    "fixture-install", "fixture-limits", digest(encode(ir)),
                    ir["model"]["name"], nonce, data["enabled"], reserve_b1=True)
    return Preflight(inputs, Decision.B1, Layout(groups, sites))


def once(path: Path, install: Path, ticket: Preflight) -> None:
    """Reserve room before search. Leave a marker even if the child fails."""
    test.assertTrue(ticket.needs_cover())
    model = ticket.inputs.model
    (entry,) = (path / "root").glob("*.spock")
    with (path / "started").open("x") as mark:
        mark.write(ticket.inputs.nonce)
    child = subprocess.run(
        [install / "spock", "check", entry.name, "--root", ".", "--model", model,
         "--workers", "1", "--local", "--no-config", "--no-cache", "--no-gpu",
         "--ignore-expect", "--json"], cwd=entry.parent, capture_output=True,
        env=dict(capture.ENV, VRAI_CAPTURE=ticket.inputs.nonce), timeout=15)
    (path / "vm.log").write_bytes(child.stderr)
    (path / "result.json").write_bytes(child.stdout)
    (path / "exit").write_text(str(child.returncode))
    test.assertEqual(child.returncode, 0, child.stderr[-400:])


def exercise(path: Path, ticket: Preflight, run: str, code: int) -> None:
    data = json.loads((path / "layout.json").read_text())
    graph = data["graph"]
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
    test.assertEqual(ir, data["program"])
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
    else:
        result = Invariant(**json.loads((path / "diagnosis.json").read_text()))
        test.assertEqual(public["outcome"], {"kind": "invariant", "name": result.name})
        violation = vm["report"]["outcome"]["InvariantViolated"]
        test.assertEqual(violation["name"], result.name)
        trace = violation["trace"]
        rows = [{"Struct": [ir["state"], v["fields"]]} for v in trace]
        test.assertEqual(rows, json.loads((path / "rows.json").read_text())["rows"])
        test.assertEqual(len(rows), result.traceStates)
    # Existing violation runs have short diagnostic run labels. The matrix
    # identity uses their digest, never a claimed sealed parent nonce.
    nonce = run if code == 0 else digest(run.encode())
    observed = Observation(digest(encode(ir)), vm["model"], nonce, ir["model"]["deadlock"],
                           not vm["continuation"], code, result, len(cover))
    retained = plan(path, nonce)
    test.assertEqual(ticket.layout, retained.layout)
    route = ticket.bind(retained.inputs, observed)
    test.assertIs(route.issuer, Reserved.B1)
    model = observed.model
    ident = dict(entry=graph["entry"], model=model, bindings=digest(encode(ir["consts"])),
                 sources=digest(source), graph=ticket.inputs.graph, settings=digest(encode(vm["settings"])),
                 tools=digest(b"fixture-install"), run=nonce)
    # Instantiate the pinned matrix's single envelope pair. Use Lean's
    # ordered keys and the captured VM rows. No serialization into a driver.
    packet = encode(dict(schema=route.packet_schema, contract=route.issuer,
                         requested=ident, observed=ident, options=data["options"], graph=graph,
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
    with test.assertRaisesRegex(Mismatch, "stale preflight"):
        ticket.bind(replace(ticket.inputs, nonce=digest(b"stale")), observed)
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
        test.assertFalse(replace(ticket, inputs=replace(ticket.inputs, reserve_b1=False)).needs_cover())
        with test.assertRaisesRegex(Mismatch, "missing cover"):
            ticket.bind(ticket.inputs, replace(observed, cover_size=0))
    else:
        with test.assertRaisesRegex(ValueError, "physical slot"):
            ticket.bind(ticket.inputs, replace(observed, result=replace(result, slot=result.slot + 1)))
    if len(data["requests"]) == 3:
        test.assertEqual(ticket.layout.sites[0], ticket.layout.sites[2])
        with test.assertRaisesRegex(Mismatch, "request site"):
            compare(parent, restage(wire, requests=data["requests"][::-1]))
    print(model, code, result, "ordered slots", data["slots"], "controls passed")


if __name__ == "__main__":
    captures, install = (Path(x).resolve() for x in sys.argv[2:])
    safe = captures / "orbit"
    label = digest(b"one ordinary orbit observation")
    retained = plan(safe, label)
    if sys.argv[1] == "observe":
        once(safe, install, retained)
    else:
        test.assertEqual(sys.argv[1], "check")
    test.assertEqual((safe / "started").read_text(), label)
    exercise(safe, retained, label, int((safe / "exit").read_text()))
    for prior in ("front", "die_hard"):
        exercise(captures / prior, plan(captures / prior, digest(prior.encode())), prior, 12)
