"""Synthetic transport controls. The archived packets themselves are #608 refusals."""
from dataclasses import asdict, replace
from functools import cache
from itertools import permutations, product
import json
import unittest

from inventory import MAIN, git
from matrix import (
    Closure, Deadlock, Exchange, Invariant, Issuer, Mismatch, Profile, Reader,
    Retained, Route, compare, digest, reader,
)

SAFE = Closure(3)
BAD = Invariant("State::no_lost_update", 0, 0, 5)
BLOCKED = Deadlock(3)
ROUTES = (
    Route(Profile.MAIN, Issuer.RECORDING, SAFE),
    Route(Profile.MAIN, Issuer.RECORDING, BAD),
    Route(Profile.MAIN, Issuer.DEADLOCK, BLOCKED),
    *(Route(profile, issuer, result)
      for profile, issuer, result in product(
          (Profile.FROZEN, Profile.COMBINED), (Issuer.SOURCE, Issuer.RECORDING), (SAFE, BAD))),
    Route(Profile.COMBINED, Issuer.DEADLOCK, BLOCKED),
)


def encode(obj: object) -> bytes:
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":")).encode()


@cache
def archive(model: str) -> bytes:
    return git("show", f"{MAIN}:ci/experimental/f0029/captures/{model}.json").encode()


@cache
def fixture(route: Route) -> tuple[Retained, Exchange]:
    # Reuse serialized domain objects. Only vary the transport envelope.
    # The synthetic deadlock shape does not claim reachable blocking.
    model = "one_proc" if route.result == SAFE else "two_procs"
    raw = archive(model)
    body = json.loads(raw)
    nonce = body["requested"]["run"]
    body["schema"] = route.packet_schema
    if isinstance(route.result, Deadlock):
        body["program"]["model"]["deadlock"] = True
        body["mandatory"].append("deadlock")
        body.update(kind="deadlock", name="", exit=11, rows=body["rows"][:3])
    if route.profile is Profile.COMBINED:
        body["contract"] = route.issuer
    packet = encode(body)
    parent = Retained(route, model, nonce, packet)
    fields = dict(schema=route.claim_schema, input=digest(packet), model=model, run=nonce,
                  result=asdict(route.result))
    issuer = None if route.profile is Profile.MAIN else route.issuer
    if issuer is not None:
        fields["contract"] = issuer
    reply = encode(fields)
    return parent, Exchange(packet, reply, digest(reply), issuer)


def reseal(wire: Exchange, **changes: object) -> Exchange:
    reply = encode({**json.loads(wire.reply), **changes})
    return replace(wire, reply=reply, process_hash=digest(reply))


def restage(wire: Exchange, **changes: object) -> Exchange:
    data = encode({**json.loads(wire.packet), **changes})
    return reseal(replace(wire, packet=data), input=digest(data))


class Compatibility(unittest.TestCase):
    matches = 0
    refusals = 0

    @classmethod
    def tearDownClass(cls) -> None:
        print(f"{cls.matches} transport matches, {cls.refusals} refusals with one reader each")

    def check_wire(self, parent: Retained, wire: Exchange, reason: str = "") -> None:
        reads: list[Route] = []

        def read(route: Route) -> Reader:
            reads.append(route)
            return reader(route)

        with self.subTest(route=parent.route, reason=reason):
            if reason:
                with self.assertRaisesRegex(Mismatch, "^" + reason + "$"):
                    compare(parent, wire, read)
            else:
                compare(parent, wire, read)
            self.assertEqual(reads, [parent.route], "tried another reader")
            if reason:
                type(self).refusals += 1
            else:
                type(self).matches += 1

    def test_matching_transport(self) -> None:
        for route in ROUTES:
            parent, wire = fixture(route)
            if route.packet_schema == "vrai.rust-search/1":
                self.assertEqual(wire.packet, archive(parent.model))
            self.check_wire(parent, wire)

    def test_every_schema_pair_in_both_directions(self) -> None:
        # Same /1 input format and same /2 reply spelling are intentional overlaps.
        for a, b in permutations(ROUTES, 2):
            parent, wire = fixture(a)
            if a.packet_schema != b.packet_schema:
                self.check_wire(parent, restage(wire, schema=b.packet_schema), "packet shape")
            if a.claim_schema != b.claim_schema:
                self.check_wire(parent, reseal(wire, schema=b.claim_schema), "claim shape")

    def test_crossed_complete_exchanges(self) -> None:
        for a, b in permutations(ROUTES, 2):
            parent, _ = fixture(a)
            _, crossed = fixture(b)
            if a.packet_schema != b.packet_schema:
                # Main recognizes both /1 and /2 shapes. Its selected arm still matters.
                readable = a.profile is Profile.MAIN and b.profile is not Profile.COMBINED
                reason = "packet version" if readable else "packet shape"
            elif a.profile is Profile.COMBINED and a.issuer != b.issuer:
                reason = "packet contract"
            elif a.result != b.result:
                reason = "capture nonce" if SAFE in (a.result, b.result) else "replay observation"
            elif a.profile != b.profile:
                reason = "claim shape"
            else:
                reason = "claim contract"
            self.check_wire(parent, crossed, reason)

    def test_v2_reply_collision(self) -> None:
        for legacy, frozen in product(
            [r for r in ROUTES if r.profile is Profile.MAIN and r.issuer is Issuer.DEADLOCK],
            [r for r in ROUTES if r.profile is Profile.FROZEN],
        ):
            for a, b in permutations((legacy, frozen)):
                parent, wire = fixture(a)
                _, other = fixture(b)
                self.assertEqual(a.claim_schema, b.claim_schema)
                self.check_wire(parent, replace(other, packet=wire.packet), "claim shape")

    def test_issuer_and_process_cannot_choose_the_route(self) -> None:
        for route in ROUTES:
            parent, wire = fixture(route)
            if route.profile is Profile.MAIN:
                self.check_wire(parent, reseal(wire, contract=route.issuer), "claim shape")
                continue
            self.check_wire(parent, reseal(wire, contract=None), "claim shape")
            self.check_wire(parent, replace(wire, process_issuer=None), "process issuer")
            for other in Issuer:
                if other == route.issuer:
                    continue
                wrong = reseal(wire, contract=other)
                reason = ("claim shape" if route.profile is Profile.FROZEN and other is Issuer.DEADLOCK
                          else "claim contract")
                self.check_wire(parent, wrong, reason)
                self.check_wire(parent, replace(wire, process_issuer=other), "process issuer")
                both = replace(wrong, process_issuer=other)
                if reason == "claim contract":
                    # Show sensitivity: even schema + process agreement + hash
                    # accepts this changed reply without the prior assignment.
                    claim = json.loads(both.reply)
                    self.assertTrue(reader(route)[1].is_valid(claim))
                    self.assertEqual(claim["contract"], both.process_issuer)
                    self.assertEqual(digest(both.reply), both.process_hash)
                self.check_wire(parent, both, reason)
                if route.profile is Profile.COMBINED:
                    self.check_wire(parent, restage(wire, contract=other), "packet contract")
                    self.check_wire(parent, restage(both, contract=other), "packet contract")

    def test_run_nonce_packet_and_digest(self) -> None:
        for route in ROUTES:
            parent, wire = fixture(route)
            donor = "two_procs" if parent.model == "one_proc" else "one_proc"
            raw = archive(donor)
            nonce = json.loads(raw)["requested"]["run"]
            self.assertNotEqual(nonce, parent.nonce)
            self.check_wire(parent, reseal(wire, run=nonce), "reply run")
            self.check_wire(parent, reseal(wire, model=donor), "reply model")
            self.check_wire(parent, reseal(wire, input=digest(raw)), "packet digest")
            self.check_wire(parent, replace(wire, process_hash=digest(raw)), "process digest")
            packet = json.loads(wire.packet)
            changed = {k: dict(packet[k], run=nonce)
                       for k in ("requested", "observed", "origin") if packet[k] is not None}
            for key, value in changed.items():
                self.check_wire(parent, restage(wire, **{key: value}), "capture nonce")
            self.check_wire(parent, reseal(restage(wire, **changed), run=nonce), "capture nonce")
            self.check_wire(parent, restage(wire, capture=json.loads(raw)["capture"]),
                            "retained packet")
            changed_bytes = wire.packet + b"\n"
            self.check_wire(parent, reseal(replace(wire, packet=changed_bytes),
                                           input=digest(changed_bytes)), "retained packet")

    def test_wrong_polarity_even_with_matching_process_digest(self) -> None:
        for route in ROUTES:
            parent, wire = fixture(route)
            for result in (SAFE, BAD, BLOCKED):
                if result == route.result:
                    continue
                shape = (route.profile is not Profile.COMBINED and
                         BLOCKED in (route.result, result))
                self.check_wire(parent, reseal(wire, result=asdict(result)),
                                "claim shape" if shape else "result")
            for exit_code in {0, 11, 12} - {json.loads(wire.packet)["exit"]}:
                self.check_wire(parent, restage(wire, exit=exit_code), "packet shape")

    def test_resealed_replies_require_utf8_without_bom(self) -> None:
        encodings = ("utf-8-sig", "utf-16", "utf-32", "utf-16-le", "utf-16-be",
                     "utf-32-le", "utf-32-be")
        for route, encoding in product(ROUTES, encodings):
            parent, wire = fixture(route)
            with self.subTest(encoding=encoding):
                raw = wire.reply.decode("utf-8").encode(encoding)
                self.assertNotEqual(raw, wire.reply)
                changed = replace(wire, reply=raw, process_hash=digest(raw))
                self.check_wire(parent, changed, "invalid UTF-8 JSON reply")

    def test_resealed_unsigned_indices_reject_negative_zero(self) -> None:
        for route in ROUTES:
            if not isinstance(route.result, Invariant):
                continue
            parent, wire = fixture(route)
            for field in ("slot", "occurrence"):
                with self.subTest(field=field):
                    # Python integers cannot preserve the sign of this JSON token.
                    key = encode(field) + b":"
                    self.assertEqual(wire.reply.count(key + b"0"), 1)
                    raw = wire.reply.replace(key + b"0", key + b"-0")
                    changed = replace(wire, reply=raw, process_hash=digest(raw))
                    self.check_wire(parent, changed, "negative zero claim number")

    def test_no_missing_duplicate_or_ambiguous_fields(self) -> None:
        for route in ROUTES:
            parent, wire = fixture(route)
            duplicated = b'{"run":' + encode(parent.nonce) + b',' + wire.reply[1:]
            self.check_wire(parent, replace(wire, reply=duplicated, process_hash=digest(duplicated)),
                            "duplicate field")
            result = asdict(route.result)
            count = "entries" if route.result == SAFE else "traceStates"
            result[count] = float(result[count])
            self.check_wire(parent, reseal(wire, result=result), "non-integer claim number")
            if route.profile is not Profile.MAIN:
                untagged = json.loads(wire.reply)
                del untagged["contract"]
                raw = encode(untagged)
                self.check_wire(parent, replace(wire, reply=raw, process_hash=digest(raw)),
                                "claim shape")
            if route.profile is Profile.COMBINED:
                self.check_wire(parent, restage(wire, contract=None), "packet shape")
                self.check_wire(parent, reseal(wire, contract="vrai.unknown/1"), "claim shape")

    def test_changed_rows_with_fresh_hashes(self) -> None:
        for route in ROUTES:
            parent, wire = fixture(route)
            field = "cover" if route.result == SAFE else "rows"
            rows = json.loads(wire.packet)[field]
            self.assertNotEqual(rows, rows[::-1])
            self.check_wire(parent, restage(wire, **{field: rows[::-1]}), "retained packet")

    def test_trace_identity_and_counts(self) -> None:
        for route in ROUTES:
            parent, wire = fixture(route)
            if route.result == SAFE:
                broken = [Closure(2)]
            elif route.result == BAD:
                broken = [replace(BAD, slot=1), replace(BAD, occurrence=1),
                          replace(BAD, name="State::other"), replace(BAD, traceStates=4)]
            else:
                broken = [Deadlock(2)]
            for result in broken:
                self.check_wire(parent, reseal(wire, result=asdict(result)), "result")
