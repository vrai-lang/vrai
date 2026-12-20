"""Producer contract checks against an accepted M8 capture. No proof credit."""

from copy import deepcopy
import json
from pathlib import Path
import sys

from issue import canonical, digest, project


def cases(saved: Path) -> None:
    row = json.loads((saved / "report.json").read_bytes())
    packet = (saved / "packet.json").read_bytes()
    original = project(canonical(row), packet)
    binding = row["artifact"]["production"]
    example = Path(__file__).parent / "examples" / Path(binding["entry"]).with_suffix(".json").name
    if original != example.read_bytes():
        raise ValueError("accepted capture no longer reproduces the portable example")
    artifact = json.loads(original)
    if digest(canonical(artifact["claim"])) != artifact["seal"]:
        raise ValueError("bad portable seal")
    if digest(canonical(artifact["surface"])) != artifact["claim"]["export"]:
        raise ValueError("bad export")
    accepted = []

    def reject(name: str, changed: dict, data: bytes = packet) -> None:
        try:
            projected = project(canonical(changed), data)
        except ValueError:
            print("refused", name)
            return
        accepted.append((name, "identical" if projected == original else "different"))

    def reseal(name: str, data: dict, changed: dict) -> None:
        request = data["request"]
        data["artifact"]["production"]["request"] = digest(canonical(request))
        changed["artifact"] = data["artifact"]
        changed["evidence"]["identity"] = request["identity"]
        wire = canonical(data)
        changed["evidence"]["receipt"] = digest(wire)
        reject(name, changed, wire)

    for code, status in [(1, "violation"), (1, "required_violation"), (15, "unsupported"),
                         (15, "load_failure"), (15, "inconclusive"), (150, None)]:
        changed = deepcopy(row)
        changed["exit"] = code
        changed["evidence"]["conclusion"]["status"] = status
        reject(status or "evidence_failure", changed)
    for field in ("claims", "mandatory"):
        changed = deepcopy(row)
        changed["evidence"][field].pop()
        reject("dropped " + field, changed)
    reject("cached", dict(row, cached=True))
    reject("stale packet", row, packet + b"\n")
    data = json.loads(packet)
    data["request"]["identity"]["model"]["binding"]["model"] = "other"
    reseal("selected model", data, deepcopy(row))
    # Keep the redundant report copies consistent so a rejection must
    # distinguish the mutation from the reviewed request itself.
    data = json.loads(packet)
    data["request"]["inductive"] = None
    reseal("null inductive names", data, deepcopy(row))
    for value in [{"witness": None}, [], ["unreviewed"]]:
        data = json.loads(packet)
        data["request"]["identity"]["certification"]["assumptions"] = value
        reseal(f"certification assumptions {value!r}", data, deepcopy(row))
    for field, value in [("witness", None), ("threads", True)]:
        data = json.loads(packet)
        limits = data["request"]["limits"]
        limits[field] = value
        changed = deepcopy(row)
        changed["limits"] = changed["attempts"][0]["limits"] = limits
        reseal("limits " + field, data, changed)
    changed = deepcopy(row)
    changed["attempts"][0]["limits"]["threads"] = True
    reseal("boolean attempt threads", json.loads(packet), changed)
    for part, field, value in [
        ("site", "lo", 0), ("site", "hi", 1), ("site", "file", "other.spock"),
        ("setting", "position", False), ("key", "occurrence", False),
        ("key", "specialization", None), ("key", "witness", None),
        ("request", "witness", None),
    ]:
        data = json.loads(packet)
        request = data["request"]["requests"][0]
        key = request["key"]
        setting = key["origin"]["setting"]
        target = {"request": request, "key": key, "setting": setting, "site": setting["site"]}
        target[part][field] = value
        changed = deepcopy(row)
        changed["evidence"]["claims"][0]["subject"] = request
        changed["evidence"]["conclusion"]["covered"][0] = key
        reseal(f"invariant {part}.{field}", data, changed)
    for field, value in [("deadlock", not binding["deadlock"]), ("carrier", "Other"), ("anchor", 999),
                         ("invariants", []), ("model", "other"),
                         ("generated", [] if binding["generated"] else ["fake"])]:
        data = json.loads(packet)
        data["artifact"]["production"][field] = value
        reseal("production " + field, data, deepcopy(row))
    for field, value in [("status", "inconclusive"), ("settings", "0" * 64),
                         ("strategy", "finite"), ("diagnostic", "no proof")]:
        changed = deepcopy(row)
        changed["attempts"][0][field] = value
        reseal("attempt " + field, json.loads(packet), changed)
    changed = deepcopy(row)
    del changed["verification"]
    reseal("missing verification", json.loads(packet), changed)
    for name, fields in [("empty verification", dict(verification=[])),
                         ("no attempt", dict(attempts=[])),
                         ("invocation", dict(invocation="0" * 64))]:
        reseal(name, json.loads(packet), dict(deepcopy(row), **fields))
    for field, value in [("schema", "vrai.evidence-report/3"), ("scope", "core")]:
        changed = deepcopy(row)
        changed["evidence"][field] = value
        reseal(field, json.loads(packet), changed)
    changed = deepcopy(row)
    changed["evidence"]["conclusion"]["stop"] = {"stage": "initial"}
    reseal("typed stop in v2", json.loads(packet), changed)
    data = json.loads(packet)
    del data["artifact"]["production"]["lean"]
    reseal("missing Lean digest", data, deepcopy(row))
    for part in [(), ("artifact",), ("artifact", "production"), ("request",),
                 ("request", "identity"), ("request", "identity", "tools")]:
        data = json.loads(packet)
        target = data
        for key in part:
            target = target[key]
        target["witness"] = None
        reseal("extra witness in " + (".".join(part) or "packet"), data, deepcopy(row))
    for bad in ["0" * 63, "A" * 64, "g" * 64, None]:
        data = json.loads(packet)
        data["artifact"]["production"]["lean"] = bad
        reseal(f"invalid Lean digest {bad!r}", data, deepcopy(row))
    for tool in ["spock", "exporter", "checker"]:
        data = json.loads(packet)
        data["request"]["identity"]["tools"][tool] = "wrong"
        reseal("invalid " + tool + " digest", data, deepcopy(row))
    data = json.loads(packet)
    data["request"]["identity"]["invocation"] = "wrong"
    reseal("invalid invocation digest", data, dict(deepcopy(row), invocation="wrong"))
    if accepted:
        raise ValueError(f"issued portable claims for {accepted}")


if __name__ == "__main__":
    cases(Path(sys.argv[1]))
