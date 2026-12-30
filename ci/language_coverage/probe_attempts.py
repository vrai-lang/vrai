"""Bind a diagnostic verdict to the final attempt in the raw CLI log."""
import re

from inventory import require


def _check_projection(reason: object, scope: object) -> None:
    omitted = scope.get("omitted") if isinstance(scope, dict) else None
    require(isinstance(omitted, list) and all(
        isinstance(item, list) and len(item) == 2 and isinstance(item[0], str)
        and type(item[1]) is int and item[1] >= 0 for item in omitted
    ), "invalid projected scope")
    require(isinstance(reason, str), "missing projection reason")
    # Match validate.projection_matches without importing its assertion-guarded corpus.
    settings = re.sub(r" at [^,]+ bytes \d+\.\.\d+", "", reason.partition(" (")[0])
    expected = ", ".join(f"{name}@{pos}" for name, pos in omitted)
    require(settings == "projected: " + expected, "projection does not match scope")


def check_attempts(attempts: list, model: str, result: dict) -> None:
    require(isinstance(attempts, list) and attempts, "missing attempts")
    require(isinstance(model, str) and model.strip(), "invalid model")
    receipt = result.get("receipt")
    status = result.get("status")
    require(isinstance(receipt, dict) and isinstance(status, str) and status and status != "unverified",
            "missing verdict")
    request = receipt.get("request")
    statement = receipt.get("statement")
    require(isinstance(request, str) and re.fullmatch(r"[0-9a-f]{64}", request)
            and request != "0" * 64, "invalid request digest")
    require(isinstance(statement, str) and statement, "missing receipt fields")
    require(all(isinstance(a, dict) and a.get("model") == model and a.get("request") == request
                for a in attempts), "attempt for another request")

    def audited(attempt):
        require(attempt.get("statement") == statement and attempt.get("status") == status,
                "audit mismatch")
        for key in ("audit", "replay"):
            cost = attempt.get(key)
            count = cost.get("processes") if isinstance(cost, dict) else None
            require(type(count) is int and count > 0, f"invalid {key} process count")

    final = attempts[-1]
    audited(final)
    if status == "verified-projected" and "scope" in result:
        _check_projection(final.get("reason"), result["scope"])
    earlier = attempts[:-1]
    # A finite retry may confirm the same projection as the preceding proposal.
    if status == "verified-projected" and earlier and earlier[-1].get("status") == status:
        proposal = earlier.pop()
        reason = final.get("reason")
        require(result.get("engine") == "finite" and final.get("route") == "whole"
                and proposal.get("route") == "proposed" and isinstance(reason, str)
                and reason.strip() not in ("", "-") and proposal.get("reason") == reason,
                "mismatched projected proposal")
        audited(proposal)
    require(all(a.get("status") == "unverified" for a in earlier), "multiple verdicts")
