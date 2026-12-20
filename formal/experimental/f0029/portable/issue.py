"""Producer-side projection of the two files saved by M8 production replay."""

import json
import math
from pathlib import Path
import sys

# Only the sender consumes M8's saved-report contract. No driver modules
# or code from the producer enter the distributed Lean reader.
PILOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(PILOT))
from driver import VERSION, check_request, decode, digest, inventory, safe
from driver_report import report_for
from production import Family, PUBLISH


def canonical(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                      allow_nan=False).encode()


def statement(name: str, text: str) -> dict:
    return dict(name="F0029.Induction.Run." + name, type=text, sha256=digest(text.encode()))


def project(saved: bytes, packet: bytes) -> bytes:
    """No invocation nonce, host paths, tool identities or proof code cross this boundary."""
    try:
        return validated_projection(saved, packet, PUBLISH)
    except (KeyError, TypeError, AttributeError, IndexError) as error:
        raise ValueError("malformed production evidence") from error


def check_binding(family: Family, q: dict, artifact: dict) -> None:
    check_request(q)
    inventory(q, family.subject())
    source = (PILOT / family.source).read_bytes()
    graph = digest(canonical([family.entry, {family.entry: source.decode()}, []]))
    binding = artifact["production"]
    expected = dict(schema="vrai.production-elab-safe/2", entry=family.entry, model=family.model,
                    carrier=family.carrier, anchor=family.anchor, deadlock=family.deadlock,
                    invariants=list(family.invariants), generated=list(family.generated),
                    claim="every_positive_n", toolchain=VERSION, request=digest(canonical(q)),
                    source=family.source_sha, graph=graph, export=family.export_sha,
                    endpoint=family.checker, endpoint_sha256=family.checker_sha)
    if (digest(source) != family.source_sha or digest(canonical(q["surface"])) != family.export_sha
            or q["identity"]["graph"] != graph or digest(canonical(binding["templates"])) != family.templates_sha
            or q["domain"] != dict(positive_atoms=dict(carrier=family.carrier))
            or canonical(artifact["subject"]) != canonical(family.subject()) or artifact["proof"] != "parametric"
            or canonical({key: binding[key] for key in expected}) != canonical(expected)):
        raise ValueError("inconsistent reviewed production binding")


def validated_projection(saved: bytes, packet: bytes, family: Family) -> bytes:
    result = report_for(saved, 0, family.entry, family.model, "auto")
    evidence = result["evidence"]
    # #582 reserves /3 for finite_only. M8 parametric evidence has one winning attempt.
    if (evidence["schema"] != "vrai.evidence-report/2" or result["strategy"] != "parametric"
            or result["selection_reason"] != "positive atom family"
            or result["retry_budget"] is not None or len(result["attempts"]) != 1
            or any("stop" in row or "load_failure" in row for row in (result, evidence, result["attempts"][0]))
            or result.get("cached", False) is not False or evidence.get("cached", False) is not False
            or digest(packet) != evidence["receipt"]):
        raise ValueError("expected a decisive safety receipt for this packet")
    phases = result["verification"]
    if ([row["phase"] for row in phases] !=
            ["InductionSelect", "ParametricInput", "ParametricBase", "ParametricStep", "DriverUniversal"]
            or any(type(row["peak_bytes"]) is not int or row["peak_bytes"] <= 0
                   or type(row["wall"]) not in (float, int) or not math.isfinite(row["wall"])
                   or row["wall"] < 0 for row in phases)):
        raise ValueError("incomplete parametric verification")
    data = decode(packet)
    q = data["request"]
    artifact = data["artifact"]
    check_binding(family, q, artifact)
    binding = artifact["production"]
    for ledger, field in (("claims", "requests"), ("mandatory", "mandatory")):
        expected = [dict(subject=item, status="established") for item in q[field]]
        if canonical(evidence[ledger]) != canonical(expected):
            raise ValueError(f"missing or altered {ledger}")
    if (canonical(data) != packet or canonical(artifact) != canonical(result["artifact"])
            or canonical(q["identity"]) != canonical(evidence["identity"])
            or canonical(q["limits"]) != canonical(result["limits"])
            or q["domain"] != evidence["domain"] or canonical(evidence["conclusion"]) != canonical(safe(q))):
        raise ValueError("inconsistent production report and packet")
    claim = dict(
        schema="vrai.portable-family/1", exit=result["exit"], verdict=result["verdict"],
        status=evidence["conclusion"]["status"], policy=result["policy"],
        requested=result["requested_strategy"], selected=result["strategy"],
        limits=q["limits"], mandatory=q["mandatory"], requests=q["requests"],
        domain=q["domain"], subject=artifact["subject"], generated=binding["generated"],
        claim=binding["claim"], source=binding["source"], graph=binding["graph"],
        export=binding["export"], toolchain=binding["toolchain"],
        templates=digest(canonical(binding["templates"])), checker=binding["endpoint_sha256"],
        reductions=[], cached=False,
        trust=["stock_lean", "reviewed_verifier", "reviewed_source_graph", "surface_quotation"],
        axioms=["Classical.choice", "Quot.sound", "propext"],
        statements=[
            statement("checkedExport", "ElabSafe (Tr.Frontend.tr raw.1) raw.2"),
            statement("checkedPublish", '∀ n : Nat, 0 < n → ElabSafe (Tr.Frontend.tr (graphAt n)) "workers"'),
        ])
    return canonical(dict(claim=claim, seal=digest(canonical(claim)), surface=q["surface"]))


if __name__ == "__main__":
    directory, output = map(Path, sys.argv[1:])
    report = project((directory / "report.json").read_bytes(), (directory / "packet.json").read_bytes())
    with output.open("xb") as stream:
        stream.write(report)
    print(f"issued {len(report)} bytes, sha256 {digest(report)}")
