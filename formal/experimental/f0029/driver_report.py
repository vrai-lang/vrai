"""Observe the experimental CLI contract. Only the installed verifier checks proofs."""

import json
import re

from driver import digest, distinct, require


def validate_attempts(result: dict) -> None:
    if "attempts" not in result and "retry_budget" not in result:
        return  # Frozen single-strategy captures.
    report = result["evidence"]
    conclusion = report["conclusion"]
    rows = result["attempts"]
    require(isinstance(rows, list) and len(rows) <= 2, "invalid attempt count")
    if not rows:
        require(conclusion["status"] == "unsupported" and result["retry_budget"] is None,
                "missing strategy attempt")
        return
    elapsed = 0
    for row in rows:
        require(all(type(row[k]) is int and row[k] >= 0 for k in ("started_ms", "proposal_ms", "wall_ms", "peak_bytes"))
                and row["started_ms"] >= elapsed
                and 0 < row["peak_bytes"] <= 16384 * 2**20 and row["proposal_ms"] <= row["wall_ms"]
                and re.fullmatch("[0-9a-f]{64}", row["settings"]), "invalid attempt metrics or settings")
        elapsed = row["started_ms"] + row["wall_ms"]
        diagnostic = row["diagnostic"]
        if row["status"] in ("unsupported", "inconclusive"):
            require(isinstance(diagnostic, str) and diagnostic.strip(), "missing attempt diagnostic")
        else:
            require(diagnostic is None, "unexpected diagnostic on proof")
        if row["cap"] is not None:
            limit = row["limits"]["states"]
            cap = row["cap"]
            require(row["strategy"] == "finite" and row["status"] in ("inconclusive", "unsupported")
                    and cap["stage"] in ("initial", "successor") and type(limit) is int
                    and cap == dict(stage=cap["stage"], admitted=limit, limit=limit),
                    "inconsistent finite cap")
    require(elapsed <= result["wall_ms"]
            and max(r["peak_bytes"] for r in rows) == result["peak_bytes"], "wrong attempt totals")
    winner = rows[0]
    if len(rows) == 2:
        first, second = rows
        budget = result["retry_budget"]
        require(budget == dict(window_ms=120000, reserve_ms=60000)
                and result["requested_strategy"] == "auto" and report["domain"] == "instance"
                and "retry_skipped" not in result and result["wall_ms"] <= budget["window_ms"]
                and second["started_ms"] + second["proposal_ms"] <= budget["window_ms"] - budget["reserve_ms"]
                and first["strategy"] == "finite" and first["selection_reason"] == "fixed instance"
                and first["status"] == "inconclusive"
                and first["cap"] == dict(stage="successor", admitted=1024, limit=1024)
                and first["limits"] == dict(states=1024, threads=1, memory_mib=16384)
                and second["strategy"] == "inductive" and second["selection_reason"] == "successor cap"
                and second["limits"] == dict(first["limits"], states=None)
                and second["status"] in ("safe", "inconclusive", "unsupported")
                and all(r["subject"] != "constraints" for r in report["mandatory"])
                and all(r["subject"]["resolution"] == "resolved" for r in report["claims"]),
                "invalid automatic induction retry")
        settings = dict(attempt=2, selected="inductive", limits=second["limits"],
                        retry=dict(budget=budget, first=first))
        packet = json.dumps(settings, sort_keys=True, ensure_ascii=False, allow_nan=False,
                            separators=(",", ":")).encode()
        require(digest(packet) == second["settings"], "unbound retry history")
        if second["status"] != "unsupported":
            winner = second
    else:
        require(rows[0]["selection_reason"] != "successor cap", "missing finite attempt")
        require(("retry_skipped" in result) == (rows[0]["cap"] is not None), "missing or extra skip")
    require(all(winner[k] == result[k] for k in ("selection_reason", "strategy", "limits"))
            and winner["settings"] == report["identity"]["settings"]
            and winner["status"] == conclusion["status"]
            and winner["diagnostic"] == conclusion.get("obligation", conclusion.get("reason")),
            "wrong selected attempt")
    if result.get("verification"):
        require(max(p["peak_bytes"] for p in result["verification"]) <= winner["peak_bytes"],
                "verification exceeds attempt peak")


def report_for(stdout: bytes, exit_code: int, entry: str, model: str, requested: str) -> dict:
    result = json.loads(stdout, object_pairs_hook=distinct)
    verdicts = {0: "certified", 1: "certified_violation", 15: "incomplete", 150: "evidence_failure"}
    require(type(result["exit"]) is int and exit_code == result["exit"] and exit_code in verdicts
            and result["verdict"] == verdicts[exit_code], "exit and verdict disagree")
    require(result["policy"] == "proof_only" and result["requested_strategy"] == requested,
            "unexpected policy or strategy request")
    if exit_code == 150:
        require(result.get("evidence") is None and result.get("artifact") is None and result.get("error")
                and result.get("verification") is None,
                "invalid evidence failure")
        return result

    report = result["evidence"]
    identity = report["identity"]
    require(report["schema"] == "vrai.evidence-report/2" and report["engine"] == "not_run"
            and report["scope"] == "surface_and_core" and report["policy"] == "proof_only",
            "expected engine-free Surface and core report")
    require(identity["model"] == dict(entry=entry, binding=dict(model=model, bindings={}))
            and identity["invocation"] == result["invocation"]
            and identity["certification"]["strategy"] == result["strategy"]
            and (requested == "auto" or requested == result["strategy"]), "wrong certification subject")
    conclusion = report["conclusion"]
    status = conclusion["status"]
    validate_attempts(result)
    if exit_code == 15:
        require(status in ("unsupported", "inconclusive") and
                conclusion.get("reason" if status == "unsupported" else "obligation"),
                "missing refusal or open obligation")
        require(all(report[field] is None for field in ("receipt", "method", "verifier"))
                and result.get("verification") is None and result["artifact"] is None,
                "incomplete report carries certification evidence")
        return result

    if exit_code == 0:
        require(status == "safe" and report["method"] == {
            "finite": "finite_closure", "inductive": "induction", "parametric": "parametric_induction"
        }[result["strategy"]], "wrong safety method or conclusion")
    else:
        require(status in ("violation", "required_violation") and report["method"] == "replay"
                and conclusion["origin"] == identity["model"], "expected replay on selected model")
    require(report["verifier"] == "stock_lean_kernel" and isinstance(report["receipt"], str)
            and re.fullmatch("[0-9a-f]{64}", report["receipt"]) is not None
            and isinstance(result["verification"], list) and result["verification"]
            and isinstance(result["artifact"], dict) and result["artifact"], "missing kernel evidence")
    return result
