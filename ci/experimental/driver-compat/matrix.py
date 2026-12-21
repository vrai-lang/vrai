"""Offline wire comparisons only. Never invoke a provider or issue a receipt."""
from __future__ import annotations

from collections.abc import Callable
from dataclasses import asdict, dataclass
from enum import Enum
from functools import cache
from hashlib import sha256
import json
from typing import Literal, Never

from jsonschema import Draft202012Validator

from inventory import B0, MAIN, git


class Issuer(str, Enum):
    SOURCE = "vrai.b0-source/1"
    RECORDING = "vrai.recording/1"
    DEADLOCK = "vrai.deadlock/1"  # proposed tag only


class Reserved(str, Enum):
    """Only a test vocabulary. Never enumerate this as a P1 provider."""
    B1 = "vrai.b1-source/1"


@dataclass(frozen=True)
class Site:
    name: str
    file: str
    lo: int
    hi: int


@dataclass(frozen=True)
class Layout:
    """Independent checked inventory. Several bounds may share a predicate."""
    predicates: tuple[tuple[str, ...], ...]
    sites: tuple[Site, ...]


class Profile(Enum):
    MAIN = "main"
    FROZEN = "isolated B0"
    COMBINED = "proposal"


@dataclass(frozen=True)
class Closure:
    entries: int
    kind: Literal["closure"] = "closure"


@dataclass(frozen=True)
class Invariant:
    name: str
    occurrence: int
    slot: int
    traceStates: int
    kind: Literal["invariant"] = "invariant"


@dataclass(frozen=True)
class Deadlock:
    traceStates: int
    kind: Literal["deadlock"] = "deadlock"


Result = Closure | Invariant | Deadlock


@dataclass(frozen=True)
class Route:
    """Supplied by the test plan, never inferred from a candidate or a log."""

    profile: Profile
    issuer: Issuer | Reserved
    result: Result
    layout: Layout | None = None

    def __post_init__(self) -> None:
        if isinstance(self.result, Deadlock) != (self.issuer is Issuer.DEADLOCK):
            raise ValueError("wrong failure contract")
        if self.issuer is Reserved.B1:
            if self.profile is not Profile.COMBINED or not self.layout or not self.layout.sites:
                raise ValueError("missing /3 reservation inventory")
            if isinstance(self.result, Invariant):
                i = self.result.occurrence
                if not 0 <= i < len(self.layout.sites) or self.layout.sites[i].name != self.result.name:
                    raise ValueError("wrong source occurrence")
                if self.result.slot != len(self.layout.predicates) + i:
                    raise ValueError("wrong physical slot")
        elif self.layout is not None:
            raise ValueError("reserved inventory on P1 route")
        if self.profile is Profile.MAIN and self.issuer is Issuer.SOURCE:
            raise ValueError("no structural issuer on main")
        if self.profile is Profile.FROZEN and self.issuer is Issuer.DEADLOCK:
            raise ValueError("no deadlock issuer on frozen B0")
        if self.issuer is Issuer.SOURCE and isinstance(self.result, Invariant):
            if self.result.slot != self.result.occurrence:
                raise ValueError("B0 has no generated prefix")

    @property
    def packet_schema(self) -> str:
        if self.profile is Profile.COMBINED:
            return "vrai.rust-search/3"
        return "vrai.rust-search/2" if self.issuer is Issuer.DEADLOCK else "vrai.rust-search/1"

    @property
    def claim_schema(self) -> str:
        if self.profile is Profile.COMBINED:
            return "vrai.rust-search-claim/3"
        if self.profile is Profile.FROZEN or self.issuer is Issuer.DEADLOCK:
            return "vrai.rust-search-claim/2"
        return "vrai.rust-search-claim/1"


@dataclass(frozen=True)
class Retained:
    route: Route
    model: str
    nonce: str
    packet: bytes


@dataclass(frozen=True)
class Exchange:
    packet: bytes
    reply: bytes
    process_hash: str
    process_issuer: Issuer | Reserved | None


def digest(data: bytes) -> str:
    return sha256(data).hexdigest()


@cache
def validators(profile: Profile) -> tuple[Draft202012Validator, Draft202012Validator]:
    """Check the actual historical schemas. Derive the scratch /3 shape in memory."""
    rev = B0 if profile is Profile.FROZEN else MAIN
    schema = json.loads(git("show", rev + ":docs/research/f0029-rust-evidence.schema.json"))
    reply = schema["$defs"]["versionedClaim" if profile is Profile.FROZEN else "claim"]
    if profile is Profile.COMBINED:
        # A distinct version on every arm. No embedded legacy packet or schema union.
        for obj, tag in ((schema, "vrai.rust-search/3"), (reply, "vrai.rust-search-claim/3")):
            obj["properties"]["schema"] = {"const": tag}
            obj["required"].append("contract")
            obj["properties"]["contract"] = {"enum": [i.value for i in (*Issuer, *Reserved)]}
        # Only the reserved arm may carry an enabled invariant. The disabled
        # and enabled P1 arms retain the original policy and mandatory checks.
        enabled = schema["then"]["properties"]
        kinds = enabled.pop("kind")
        schema["then"].update({
            "if": {"properties": {"contract": {"const": Reserved.B1.value}}},
            "then": {"properties": {"kind": {"enum": ["ok", "invariant"]}}},
            "else": {"properties": {"kind": kinds}},
        })
        schema["else"]["properties"]["contract"] = {"not": {"const": Reserved.B1.value}}
        for arm in schema["oneOf"]:
            del arm["properties"]["schema"]
        for branch in ("if", "then", "else"):
            del reply[branch]  # main chooses the reply version by polarity
    Draft202012Validator.check_schema(schema)
    packet = Draft202012Validator(schema)
    return packet, packet.evolve(schema=reply)


class Mismatch(ValueError):
    pass


def distinct(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise Mismatch("duplicate field")
    return obj


def claim_integer(value: str) -> int:
    # serde_json treats -0 as floating point. int("-0") would lose that distinction.
    if value == "-0":
        raise Mismatch("negative zero claim number")
    return int(value)


def not_integer(value: str) -> Never:
    # JSON Schema treats 3.0 as integral, but a Rust unsigned field rejects it.
    raise Mismatch("non-integer claim number")


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise Mismatch(reason)


Reader = tuple[Draft202012Validator, Draft202012Validator]


def reader(route: Route) -> Reader:
    return validators(route.profile)


def compare(parent: Retained, wire: Exchange,
            lookup: Callable[[Route], Reader] = reader) -> None:
    """One fixed reader. Success means transport agreement only, even on withheld data."""
    route = parent.route
    packet_schema, claim_schema = lookup(route)
    packet = json.loads(wire.packet, object_pairs_hook=distinct)
    require(packet_schema.is_valid(packet), "packet shape")
    require(packet["schema"] == route.packet_schema, "packet version")
    if route.profile is Profile.COMBINED:
        require(packet["contract"] == route.issuer, "packet contract")
    ids = [packet["requested"], packet["observed"]]
    if packet["origin"] is not None:
        ids.append(packet["origin"])
    require(all(i["run"] == parent.nonce for i in ids), "capture nonce")
    require(all(i["model"] == parent.model for i in ids), "capture model")
    result = route.result
    if isinstance(result, Closure):
        require(packet["kind"] == "ok" and packet["distinct"] == len(packet["cover"])
                == result.entries, "closure observation")
    else:
        require(packet["kind"] == result.kind and len(packet["rows"]) == result.traceStates,
                "replay observation")
        if isinstance(result, Invariant):
            require(packet["name"] == result.name, "reported invariant")
    if route.issuer is Issuer.SOURCE:
        require(packet["program"]["model"]["deadlock"] is False, "B0 policy")
    if route.layout is not None:
        require(len(packet["requests"]) == len(route.layout.sites), "request count")
        for i, (request, site) in enumerate(zip(packet["requests"], route.layout.sites)):
            key = request["key"]
            setting = key["origin"]["setting"]
            require(key["occurrence"] == setting["position"] == i and key["name"] == site.name
                    and setting["site"] == dict(file=site.file, lo=site.lo, hi=site.hi),
                    "request site")
    require(parent.packet == wire.packet, "retained packet")
    require(wire.process_hash == digest(wire.reply), "process digest")
    try:
        # Passing bytes to json.loads would auto-detect UTF-16/32 and strip a BOM.
        text = wire.reply.decode("utf-8")
        claim = json.loads(text, object_pairs_hook=distinct, parse_int=claim_integer,
                           parse_float=not_integer, parse_constant=not_integer)
    except (UnicodeDecodeError, json.JSONDecodeError) as error:
        raise Mismatch("invalid UTF-8 JSON reply") from error
    require(claim_schema.is_valid(claim), "claim shape")
    require(claim["schema"] == route.claim_schema, "claim version")
    expected = None if route.profile is Profile.MAIN else route.issuer
    require(claim.get("contract") == expected, "claim contract")
    require(wire.process_issuer == expected, "process issuer")
    require(claim["input"] == digest(parent.packet), "packet digest")
    require(claim["run"] == parent.nonce, "reply run")
    require(claim["model"] == parent.model, "reply model")
    require(claim["result"] == asdict(result), "result")
