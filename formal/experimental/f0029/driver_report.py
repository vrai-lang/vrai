"""Observe the experimental CLI contract. Only the installed verifier checks proofs."""

import json
import re

from driver import digest, distinct, require


def validate_attempts(result: dict) -> None:
    failed = result["exit"] == 150
    if "attempts" not in result and "retry_budget" not in result:
        require(result.get("selection_reason") != "successor cap", "missing retry history")
        return  # Frozen single-strategy captures.
    report = result.get("evidence")
    conclusion = None if failed else report["conclusion"]
    rows = result["attempts"]
    require(isinstance(rows, list) and len(rows) <= 2, "invalid attempt count")
    if not rows:
        require(result.get("selection_reason") != "successor cap" and
                (failed or (conclusion["status"] == "unsupported" and result["retry_budget"] is None)),
                "missing strategy attempt")
        return
    elapsed = 0
    for index, row in enumerate(rows):
        require((row["status"] == "evidence_failure") == (failed and index == len(rows) - 1),
                "only the final attempt can fail")
        require(all(type(row[k]) is int and row[k] >= 0 for k in ("started_ms", "wall_ms"))
                and row["started_ms"] >= elapsed
                and re.fullmatch("[0-9a-f]{64}", row["settings"]), "invalid attempt metrics or settings")
        elapsed = row["started_ms"] + row["wall_ms"]
        if failed and index == len(rows) - 1:
            # A verifier or recheck can fail before all phase metrics exist.
            require(row["status"] == "evidence_failure" and row["diagnostic"] == result["error"]
                    and all(row[k] == result[k] for k in ("strategy", "selection_reason", "limits"))
                    and result["requested_strategy"] in ("auto", row["strategy"]),
                    "wrong failed attempt")
            continue
        require(type(row["peak_bytes"]) is int and 0 < row["peak_bytes"] <= 16384 * 2**20
                and type(row["proposal_ms"]) is int and 0 <= row["proposal_ms"] <= row["wall_ms"],
                "invalid attempt measurements")
        diagnostic = row["diagnostic"]
        if row["status"] in ("unsupported", "inconclusive"):
            require(isinstance(diagnostic, str) and diagnostic.strip(), "missing attempt diagnostic")
        else:
            require(diagnostic is None, "unexpected diagnostic on proof")
        if row["cap"] is not None:
            limit = row["limits"]["states"]
            cap = row["cap"]
            require(row["strategy"] in ("finite", "finite_only")
                    and row["status"] in ("inconclusive", "unsupported")
                    and cap["stage"] in ("initial", "successor") and type(limit) is int
                    and cap == dict(stage=cap["stage"], admitted=limit, limit=limit),
                    "inconsistent finite cap")
    require(elapsed <= result["wall_ms"]
            and (failed or max(r["peak_bytes"] for r in rows) == result["peak_bytes"]), "wrong attempt totals")
    winner = rows[0]
    if len(rows) == 2:
        first, second = rows
        budget = result["retry_budget"]
        require(budget == dict(window_ms=120000, reserve_ms=60000)
                and result["requested_strategy"] == "auto" and "retry_skipped" not in result
                and first["strategy"] == "finite" and first["selection_reason"] == "fixed instance"
                and first["status"] == "inconclusive"
                and first["cap"] == dict(stage="successor", admitted=1024, limit=1024)
                and first["limits"] == dict(states=1024, threads=1, memory_mib=16384)
                and second["strategy"] == "inductive" and second["selection_reason"] == "successor cap"
                and second["limits"] == dict(first["limits"], states=None),
                "invalid automatic induction retry")
        settings = dict(attempt=2, selected="inductive", limits=second["limits"],
                        retry=dict(budget=budget, first=first))
        packet = json.dumps(settings, sort_keys=True, ensure_ascii=False, allow_nan=False,
                            separators=(",", ":")).encode()
        require(digest(packet) == second["settings"], "unbound retry history")
        if failed:
            return
        require(report["domain"] == "instance" and result["wall_ms"] <= budget["window_ms"]
                and second["started_ms"] + second["proposal_ms"] <= budget["window_ms"] - budget["reserve_ms"]
                and second["status"] in ("safe", "inconclusive", "unsupported")
                and all(r["subject"] != "constraints" for r in report["mandatory"])
                and all(r["subject"]["resolution"] == "resolved" for r in report["claims"]),
                "invalid automatic induction result")
        if second["status"] != "unsupported":
            winner = second
    else:
        require(rows[0]["selection_reason"] != "successor cap", "missing finite attempt")
        if failed:
            return
        if result["strategy"] == "finite_only":
            require("retry_skipped" not in result and result["retry_budget"] is None,
                    "finite-only has no retry")
        else:
            require(("retry_skipped" in result) == (rows[0]["cap"] is not None), "missing or extra skip")
    require(all(winner[k] == result[k] for k in ("selection_reason", "strategy", "limits"))
            and winner["settings"] == report["identity"]["settings"]
            and winner["status"] == conclusion["status"]
            and winner["diagnostic"] == conclusion.get("obligation", conclusion.get("reason")),
            "wrong selected attempt")
    if result.get("verification"):
        require(max(p["peak_bytes"] for p in result["verification"]) <= winner["peak_bytes"],
                "verification exceeds attempt peak")


DECISIVE = {"safe": {"status", "covered", "mandatory", "obligations"},
            "violation": {"status", "key", "origin", "trace", "slot"},
            "required_violation": {"status", "origin", "trace", "failure"}}
LOAD_FAILURES = {"constant_fault": {"key"}, "assumption_fault": {"index"},
                 "assumption_rejected": {"index"}, "init_fault": set(), "no_initial_state": set()}
EXHAUSTION = {"states": {"phase", "stage", "limit", "observed"},
              "time": {"phase", "limit_ms", "observed_ms"}}


def load_failure_values(failure: dict) -> bool:
    index, key = failure.get("index", 0), failure.get("key", "key")
    return type(index) is int and index >= 0 and type(key) is str and key != ""


def row_reason(row: object) -> tuple[str, str, object]:
    """A row's status, its reason, and the reason's resource, or a malformed report."""
    why = row.get("why") if isinstance(row, dict) else None
    require(isinstance(why, dict) and isinstance(row.get("status"), str)
            and isinstance(why.get("reason"), str), "malformed finite-only row")
    return row["status"], why["reason"], why.get("resource")


def rows_v3(conclusion: dict, report: dict, cap: dict | None) -> None:
    """Contract 3.3: every claim and mandatory row carries the conclusion's own status."""
    status = conclusion["status"]
    claims, mandatory = report["claims"], report["mandatory"]
    require(isinstance(claims, list) and isinstance(mandatory, list)
            and all(isinstance(row, dict) and isinstance(row.get("subject"), dict) for row in claims)
            and all(isinstance(row, dict) and isinstance(row.get("subject"), str) for row in mandatory),
            "malformed finite-only row")
    subjects = {row["subject"] for row in mandatory}
    # Only a refusal before search can carry the constraints row.
    require(status == "unsupported" or "constraints" not in subjects, "constraints row without refusal")
    resource = None
    if status == "inconclusive":
        resource = conclusion["stop"]["resource"] if isinstance(conclusion.get("stop"), dict) else None
        require(isinstance(resource, str), "malformed finite-only stop")
    # An unresolved request is refused as unresolved, whatever else happened. Only a
    # refusal can sit beside one, because the first unresolved request prevails.
    unresolved = [row for row in claims if row["subject"].get("resolution") != "resolved"]
    for row in unresolved:
        require(row_reason(row)[:2] == ("unsupported", "unresolved"),
                "finite-only rows disagree with the conclusion")
    resolved = [row for row in claims if row["subject"].get("resolution") == "resolved"]
    reasons = [row_reason(row) for row in resolved + mandatory]
    if status != "unsupported":
        require(not unresolved, "finite-only rows disagree with the conclusion")
        expected = (("unchecked", "prerequisite_unavailable") if status == "load_failure"
                    else ("unknown", "budget"))
        require(all(got[:2] == expected and (resource is None or got[2] == resource) for got in reasons),
                "finite-only rows disagree with the conclusion")
        return
    affected = conclusion["affected"]
    require(isinstance(affected, list), "malformed refusal")
    keys = [row["subject"].get("key") for row in claims]
    # Rust checks that every affected key names a request in the inventory.
    require(all(key in keys for key in affected), "finite-only rows disagree with the conclusion")
    # Rust derives rows from the candidate before the first unresolved request prevails, so a
    # refusal has one of the row sets in contract 3.3, each accepted as Rust writes it.
    refused = ("unsupported", "refused")
    unchecked = ("unchecked", "prerequisite_unavailable")
    # 1. The candidate was this refusal: affected resolved rows are refused, and the rest are
    #    unchecked, or every row is refused when no request is named.
    candidate = [refused if not affected or row["subject"].get("key") in affected else unchecked
                 for row in resolved] + [refused if not affected else unchecked] * len(mandatory)
    if [got[:2] for got in reasons] == candidate:
        return
    # 2 and 3. The first unresolved request prevailed over a load failure or over a stop.
    prevailed = bool(unresolved) and affected == [unresolved[0]["subject"].get("key")]
    if prevailed and all(got[:2] == unchecked for got in reasons):
        return
    budgets = {got[2] for got in reasons}
    require(prevailed and all(got[:2] == ("unknown", "budget") for got in reasons)
            and len(budgets) == 1 and budgets <= set(EXHAUSTION)
            and (cap is not None) == (budgets == {"states"}),
            "finite-only rows disagree with the conclusion")


def incomplete_v3(conclusion: dict, result: dict) -> None:
    """A finite-only exit-15 conclusion. Its cause is typed, never read from text, and its
    values agree with the effective limits and the single attempt's cap."""
    status = conclusion["status"]
    rows = result["attempts"]
    # A refusal may come before any attempt. Every other stop comes from the one attempt.
    require(len(rows) == 1 or (status == "unsupported" and not rows), "finite-only has one attempt")
    cap = rows[0]["cap"] if rows else None
    if status == "unsupported":
        require(set(conclusion) == {"status", "reason", "affected"} and conclusion["reason"],
                "malformed refusal")
    elif status == "load_failure":
        failure = conclusion.get("failure")
        require(set(conclusion) == {"status", "failure"} and isinstance(failure, dict)
                and set(failure) - {"kind"} == LOAD_FAILURES.get(failure.get("kind"))
                and load_failure_values(failure) and cap is None, "malformed load failure")
    else:
        stop = conclusion.get("stop")
        require(status == "inconclusive" and set(conclusion) == {"status", "obligation", "stop"}
                and conclusion["obligation"] and isinstance(stop, dict)
                and stop.get("kind") == "exhausted" and stop.get("phase") == "search"
                and set(stop) - {"kind", "resource"} == EXHAUSTION.get(stop.get("resource")),
                "malformed finite-only stop")
        limits = result["limits"]
        if stop["resource"] == "states":
            limit = limits["states"]
            require(stop["limit"] == stop["observed"] == limit
                    and cap == dict(stage=stop["stage"], admitted=limit, limit=limit),
                    "finite-only stop disagrees with its limits or cap")
        else:
            require(stop["limit_ms"] == limits["wall_ms"] and type(stop["observed_ms"]) is int
                    and stop["observed_ms"] >= stop["limit_ms"] and cap is None,
                    "finite-only stop disagrees with its limits or cap")
    rows_v3(conclusion, result["evidence"], cap)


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
        validate_attempts(result)
        return result

    report = result["evidence"]
    identity = report["identity"]
    # Each version is read with its own rules. Finite-only alone writes /3.
    version = {"vrai.evidence-report/2": 2, "vrai.evidence-report/3": 3}.get(report["schema"])
    require(version == (3 if result["strategy"] == "finite_only" else 2), "wrong report version")
    require(report["engine"] == "not_run"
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
        if version == 2:
            require(status in ("unsupported", "inconclusive") and "stop" not in conclusion and
                    conclusion.get("reason" if status == "unsupported" else "obligation"),
                    "missing refusal or open obligation")
        else:
            incomplete_v3(conclusion, result)
        require(all(report[field] is None for field in ("receipt", "method", "verifier"))
                and result.get("verification") is None and result["artifact"] is None,
                "incomplete report carries certification evidence")
        return result

    # Decisive conclusions carry exactly their variant's fields, in every version.
    optional = {"size"} if status in ("violation", "required_violation") else set()
    require(set(conclusion) - optional == DECISIVE.get(status), "unexpected conclusion fields")
    if exit_code == 0:
        require(status == "safe" and report["method"] == {
            "finite": "finite_closure", "finite_only": "finite_closure", "inductive": "induction",
            "parametric": "parametric_induction"
        }[result["strategy"]], "wrong safety method or conclusion")
    else:
        require(status in ("violation", "required_violation") and report["method"] == "replay"
                and conclusion["origin"] == identity["model"], "expected replay on selected model")
    require(report["verifier"] == "stock_lean_kernel" and isinstance(report["receipt"], str)
            and re.fullmatch("[0-9a-f]{64}", report["receipt"]) is not None
            and isinstance(result["verification"], list) and result["verification"]
            and isinstance(result["artifact"], dict) and result["artifact"], "missing kernel evidence")
    return result
