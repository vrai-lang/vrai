"""Post-capture observations. Only a separate verifier run can recheck a packet."""

from copy import deepcopy
from dataclasses import dataclass
import json
import math
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from cohort_packet import PHASES, assumptions, verify_report
from cohort_sources import selected
from driver import (PRODUCTION_ENDPOINT, VERSION, check_request, decode, digest, encode, induction_claim,
                    require, safe)
from driver_report import report_for


@dataclass(frozen=True)
class Snapshot:
    record: dict
    files: dict[str, bytes]
    stdout: bytes


def materialize(directory: Path, case: dict, files: dict[str, bytes]) -> None:
    require({name: digest(body) for name, body in files.items()} == case["files"],
            "source snapshot differs from author manifest")
    for name, body in files.items():
        path = directory / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as stream:
            stream.write(body)


def wire(data: dict) -> bytes:
    return json.dumps(data, ensure_ascii=False, sort_keys=True, allow_nan=False,
                      separators=(",", ":")).encode()


def export(installation: Path, files: dict[str, bytes], case: dict, graph: str) -> dict:
    dump = installation / "proof-only" / "surface_ast_dump"
    # The exporter takes paths. Supply only the bytes retained at validation.
    with TemporaryDirectory(dir="/private/tmp") as tmp:
        materialize(Path(tmp), case, files)
        run = subprocess.run([dump, case["entry"]], cwd=tmp, env=dict(os.environ, VRAI_CAPTURE="1"),
                             check=True, capture_output=True)
    surface = decode(run.stdout)
    paths = [f["path"] for f in surface["files"]]
    require(surface["entry"] == case["entry"] == paths[0] and case["model"] in surface["models"]
            and sorted(paths) == sorted(case["files"]), "incomplete or changed source graph")
    edges = {line.removeprefix(b"#273 edges ") for line in run.stderr.splitlines()
             if line.startswith(b"#273 edges ")}
    require(len(edges) == 1, "ambiguous resolution edges")
    texts = {name: files[name].decode() for name in paths}
    require(digest(encode([case["entry"], texts, decode(edges.pop())])) == graph, "source graph mismatch")
    return surface


def request(row: dict, surface: dict, case: dict) -> dict:
    report = row["evidence"]
    identity = report["identity"]
    model, = [i["Model"] for i in surface["files"][0]["ast"]["items"]
              if "Model" in i and i["Model"]["name"]["text"] == case["model"]]
    expected = selected(case["entry"], model, "blind", "")
    requests = [r["subject"] for r in report["claims"]]
    mandatory = [r["subject"] for r in report["mandatory"]]
    require(model["base"] is None and tuple(sorted(mandatory)) == expected.mandatory
            and tuple(r["key"]["name"] for r in requests) == expected.invariants,
            "request inventory differs from input")
    for i, item in enumerate(requests):
        key = item["key"]
        require(item["resolution"] == "resolved" and key["kind"] == "invariant"
                and key["model"] == identity["model"] and not key["specialization"]
                and key["occurrence"] == key["origin"]["setting"]["position"] == i,
                "wrong request identity or order")
    hints = [e["Set"]["value"]["kind"]["Seq"] for e in model["entries"]
             if "Set" in e and e["Set"]["key"]["text"] == "inductive"]
    require(len(hints) <= 1, "duplicate strengthening")
    auxiliary = ["::".join(s["text"] for s in ref["kind"]["Path"]["segments"])
                 for ref in (hints[0] if hints else [])]
    domain = dict(positive_atoms=dict(carrier=case["carrier"])) if "carrier" in case else "instance"
    require(report["domain"] == domain, "wrong proof domain")
    q = dict(identity=identity, surface=surface, domain=domain, limits=row["limits"],
             requests=requests, mandatory=mandatory, assumptions=assumptions(surface, case["model"]),
             inductive=auxiliary)
    if row["selection_reason"] == "successor cap":
        q["retry"] = dict(budget=row["retry_budget"], first=row["attempts"][0])
    check_request(q)
    return q


def verify_proof(row: dict, q: dict, *, production: bool | None = None) -> None:
    # Offline readings also cover archived structural receipts. Live callers
    # always supply an installation capability and require the current format.
    artifact = row["artifact"]
    archived = production is None and "required_endpoint" not in artifact
    phases = row["verification"]
    wanted = (PHASES if row["strategy"] == "inductive" else
              ["InductionSelect", "ParametricInput", "ParametricBase", "ParametricStep",
               "FamilyActionEvidence", "FamilyStartEvidence", "FamilyPredicateEvidence",
               "FamilyModelEvidence", "FamilyInductionEvidence", "DriverUniversal"])
    require([p["phase"] for p in phases] == wanted and all(
        set(p) == ({"phase", "peak_bytes", "wall", "backing"}
                   if p["phase"] == "DriverUniversal" and not archived
                   else {"phase", "peak_bytes", "wall"}) and type(p["peak_bytes"]) is int
        and 0 < p["peak_bytes"] <= 16384 * 2**20 and type(p["wall"]) in (float, int)
        and math.isfinite(p["wall"]) and p["wall"] > 0 for p in phases), "wrong induction phases")
    claim = induction_claim(q, artifact["subject"], production=production is True)
    if archived:
        claim.pop("required_endpoint", None)
    elif row["strategy"] == "parametric":
        backing = "production" if claim["required_endpoint"] == PRODUCTION_ENDPOINT else "structural"
        require(phases[-1]["backing"] == backing, "wrong family verification backing")
    require(encode(claim) == encode(artifact)
            and encode(row["evidence"]["conclusion"]) == encode(safe(q)), "wrong induction claim")


def observe(installation: Path, tools: dict, case: dict, snapshot: Snapshot) -> tuple[dict, bytes | None]:
    code = snapshot.record["exit"]
    row = report_for(snapshot.stdout, code, case["entry"], case["model"], "auto")
    if code == 150:
        return dict(status="evidence_failure", reason=row["error"], strategy=row.get("strategy"),
                    attempts=row.get("attempts", [])), None
    report = row["evidence"]
    identity = report["identity"]
    conclusion = report["conclusion"]
    status = conclusion["status"]
    data = dict(status=status, method=report["method"], strategy=row["strategy"],
                attempts=row.get("attempts", []), graph=identity["graph"], domain=report["domain"],
                invocation=row["invocation"], trust=identity["certification"]["assumptions"],
                invariants=[r["subject"]["key"]["name"] for r in report["claims"]])
    if code == 15:
        data["reason"] = conclusion["reason" if status == "unsupported" else "obligation"]
        if status == "unsupported":
            return data, None
    require(identity["tools"] == tools and identity["certification"]["toolchain"] == VERSION,
            "installation does not match receipt")
    surface = export(installation, snapshot.files, case, identity["graph"])
    q = request(row, surface, case)
    data["inductive"] = q["inductive"]
    if code == 15:
        return data, None
    artifact = row["artifact"]
    if status == "safe":
        require(all(r["status"] == "established" for r in report["claims"] + report["mandatory"]),
                "unestablished obligation")
    if row["strategy"] == "finite":
        require(row["limits"]["states"] == 1024, "changed cap")
        verify_report(row)
        evidence = artifact["evidence"]
        if status == "safe":
            data["states"] = len(evidence["closure"]["states"])
        else:
            data["trace_states"] = len(evidence["failure"]["trace"])
            data["failure"] = evidence["failure"]["reason"]
            if status == "violation":
                data.update(occurrence=conclusion["key"]["occurrence"], slot=conclusion["slot"])
    else:
        require(code == 0 and row["strategy"] in ("inductive", "parametric"), "wrong proof strategy")
        verify_proof(row, q, production=(installation / "proof-only" / "production").is_dir())
    packet = wire(dict(request=q, artifact=artifact))
    require(digest(packet) == report["receipt"], "receipt does not bind frozen input")
    data.update(artifact_bytes=len(encode(artifact)), receipt=report["receipt"],
                verifier_peak_bytes=max(p["peak_bytes"] for p in row["verification"]))
    return data, packet


def matches(result: dict, expected: dict, track: str) -> bool:
    if (result["status"] != expected["verdict"] or result.get("invariants") != expected["invariants"]
            or result.get("strategy") != track):
        return False
    if track == "inductive" and not result.get("inductive"):
        return False
    if result["status"] == "inconclusive":
        return result["reason"].startswith(expected["phase"] + ":")
    if result["status"] == "violation":
        return result["occurrence"] == expected["occurrence"]
    if result["status"] == "required_violation":
        return encode(result["failure"]) == encode(expected["failure"])
    return result["status"] == "safe"


def damage(packet: dict) -> dict:
    artifact = deepcopy(packet["artifact"])
    evidence = artifact["evidence"]
    if "closure" in evidence:
        evidence["closure"]["states"].pop()
    else:
        evidence["failure"]["reason"]["invariant"]["slot"] += 1
    return artifact
