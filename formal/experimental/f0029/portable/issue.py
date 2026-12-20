"""Producer-side projection of the two files saved by M8 production replay."""

from hashlib import sha256
import json
from pathlib import Path
import sys


def canonical(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False,
                      allow_nan=False).encode()


def digest(data: bytes) -> str:
    return sha256(data).hexdigest()


def unique(items: list[tuple[str, object]]) -> dict:
    result = dict(items)
    if len(result) != len(items):
        raise ValueError("duplicate key")
    return result


def statement(name: str, text: str) -> dict:
    return dict(name="F0029.Induction.Run." + name, type=text, sha256=digest(text.encode()))


def project(saved: bytes, packet: bytes) -> bytes:
    """No invocation nonce, host paths, tool identities or proof code cross this boundary."""
    result = json.loads(saved, object_pairs_hook=unique)
    if (result["exit"], result["verdict"], result["policy"], result["strategy"]) != (
            0, "certified", "proof_only", "parametric"):
        raise ValueError("expected a certified proof-only family")
    evidence = result["evidence"]
    if (evidence["schema"] not in {"vrai.evidence-report/2", "vrai.evidence-report/3"}
            or evidence["conclusion"]["status"] != "safe" or evidence["engine"] != "not_run"
            or evidence["verifier"] != "stock_lean_kernel" or evidence["policy"] != "proof_only"
            or result.get("cached", False) is not False or evidence.get("cached", False) is not False
            or evidence["method"] != "parametric_induction" or digest(packet) != evidence["receipt"]):
        raise ValueError("expected a decisive safety receipt for this packet")
    data = json.loads(packet, object_pairs_hook=unique)
    q = data["request"]
    artifact = data["artifact"]
    binding = artifact["production"]
    for ledger, field in (("claims", "requests"), ("mandatory", "mandatory")):
        expected = [dict(subject=item, status="established") for item in q[field]]
        if canonical(evidence[ledger]) != canonical(expected):
            raise ValueError(f"missing or altered {ledger}")
    if (canonical(data) != packet or canonical(artifact) != canonical(result["artifact"])
            or q["identity"] != evidence["identity"] or q["limits"] != result["limits"]
            or q["domain"] != evidence["domain"] or q["mandatory"] != evidence["conclusion"]["mandatory"]
            or [r["key"] for r in q["requests"]] != evidence["conclusion"]["covered"]
            or evidence["conclusion"]["obligations"] != len(q["requests"]) + len(q["mandatory"])
            or q["identity"]["graph"] != binding["graph"] or q["surface"]["entry"] != binding["entry"]
            or binding["schema"] != "vrai.production-elab-safe/2"
            or binding["request"] != digest(canonical(q))
            or binding["export"] != digest(canonical(q["surface"]))):
        raise ValueError("inconsistent production report and packet")
    if binding["entry"] != "publish.spock" or binding["endpoint"] != "ProductionEndpoints":
        raise ValueError("unsupported portable family")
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
