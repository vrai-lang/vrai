"""Paired verdict rows for the B0 comparison, shared by controls and the corpus runner.

The source side is a strict CLI report (contract vrai.b0-source/1). The legacy side
is the reference claim for the identical retained packet. A pair disagrees when
the verdict kind or any result field differs, when either side is missing, or when
the legacy side fails to certify. Nothing is inferred from a missing side.
"""
from __future__ import annotations

KIND = {"closure": "certified", "invariant": "certified_violation"}
STRICT_EXIT = {"certified": 0, "certified_violation": 1}
ENGINE_EXIT = {"certified": 0, "certified_violation": 12}
SOURCE = "vrai.b0-source/1"
MODELS = ("b0_safe", "b0_bad", "continuation_free")
# model: (contract, engine exit, strict exit, verdict)
EXPECT = {
    "b0_safe": (SOURCE, 0, 0, "certified"),
    "b0_bad": (SOURCE, 12, 1, "certified_violation"),
    "continuation_free": ("vrai.recording/1", 0, 0, "certified"),
}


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
        row["disagreement"] = _source_problem(report, strict_exit, legacy_verdict(legacy))
    return row


def _source_problem(report: dict, strict_exit: int, legacy: str | None) -> str | None:
    """The source side must stand on its own: verdict, claim, exits and legacy verdict all agree."""
    claim = report.get("claim") or {}
    verdict = report.get("verdict")
    if verdict not in STRICT_EXIT:
        return f"source verdict {verdict!r} is not a certified verdict"
    if claim.get("contract") != SOURCE:
        return "source contract is not the B0 source contract"
    if KIND.get((claim.get("result") or {}).get("kind")) != verdict:
        return "source verdict contradicts its own claim"
    if legacy != verdict:
        return "source and legacy verdicts differ"
    if strict_exit != STRICT_EXIT[verdict] or report.get("exit") != strict_exit:
        return "strict exit does not match the verdict"
    if (report.get("engine") or {}).get("exit") != ENGINE_EXIT[verdict]:
        return "engine exit does not match the verdict"
    return None


def judge(model: str, strict_exit: int, report: dict) -> list[str]:
    """Every way a control run departs from its disclosed expectation. Empty means as expected."""
    contract, engine_exit, strict, verdict = EXPECT[model]
    claim = report.get("claim") or {}
    got = dict(contract=claim.get("contract"), model=claim.get("model"), verdict=report.get("verdict"),
               strict_exit=strict_exit, report_exit=report.get("exit"), engine_exit=(report.get("engine") or {}).get("exit"))
    want = dict(contract=contract, model=model, verdict=verdict, strict_exit=strict, report_exit=strict,
                engine_exit=engine_exit)
    return [f"{k}: expected {want[k]!r}, got {got[k]!r}" for k in want if got[k] != want[k]]


def verify(rows: list[dict]) -> list[str]:
    """Check a controls.json from the stored evidence alone, trusting none of its own verdict fields."""
    names = [r.get("model") for r in rows]
    if sorted(map(str, names)) != sorted(MODELS):
        return [f"control set is {names}, expected exactly {list(MODELS)}"]
    problems = []
    for r in rows:
        model = r["model"]
        problems += [f"{model} {p}" for p in judge(model, r["strict_exit"], r["report"])]
        if EXPECT[model][0] != SOURCE:
            continue
        p = pair(r["report"], r["strict_exit"], r.get("reference"), r["wall_s"], r["peak_bytes"], r["receipt_bytes"])
        if p["disagreement"]:
            problems.append(f"{model} pair: {p['disagreement']}")
    return problems
