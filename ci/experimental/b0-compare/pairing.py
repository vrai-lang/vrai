"""Paired verdict rows for the B0 comparison, shared by controls and the corpus runner.

The source side is a strict CLI report (contract vrai.b0-source/1). The legacy side
is the reference claim for the identical retained packet. A pair disagrees when
the verdict kind or any result field differs, when either side is missing, or when
the legacy side fails to certify. Nothing is inferred from a missing side.
"""
from __future__ import annotations

KIND = {"closure": "certified", "invariant": "certified_violation"}


def legacy_verdict(claim: dict | None) -> str | None:
    if not claim:
        return None
    return KIND.get(claim.get("result", {}).get("kind"))


def pair(report: dict, strict_exit: int, ref: dict | None, wall_s: float, peak_bytes: int, receipt_bytes: int) -> dict:
    claim = report.get("claim") or {}
    legacy = (ref or {}).get("claim")
    row = dict(source_verdict=report.get("verdict"), receipt_contract=claim.get("contract"),
               strict_exit=strict_exit, legacy_verdict=legacy_verdict(legacy), wall_s=wall_s,
               peak_bytes=peak_bytes, receipt_bytes=receipt_bytes,
               legacy_wall_s=(ref or {}).get("wall_s"), legacy_peak_bytes=(ref or {}).get("peak_bytes"))
    if ref is None or ref.get("status") != "certified" or legacy is None:
        row["disagreement"] = "legacy reference missing or not certified: " + str((ref or {}).get("status"))
    elif claim.get("result") != legacy.get("result") or claim.get("model") != legacy.get("model"):
        row["disagreement"] = "result differs"
    elif claim.get("input") != legacy.get("input"):
        row["disagreement"] = "packet identity differs"
    else:
        row["disagreement"] = None
    return row
