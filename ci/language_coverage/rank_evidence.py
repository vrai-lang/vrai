"""Offline expectations for the experimental rank_controls pair.

Apply to run.collect cases alongside validate.observation. The matrix still owns
the common envelope and audit checks. Only the kernel controls check the edge.
"""
from hashlib import sha256
import json
from pathlib import Path
import re

from cases import BIN, CLI
from inventory import require
from validate import final_audit

ENTRY = "ci/language_pairs/last/rank_controls.spock"


def _projected(case: dict, model: str, rank: str, outcome: str, source: str) -> str:
    require(case["command"] == [BIN, "check", ENTRY, "--model", model]
            and case["files"] == {ENTRY: source} and case["lowered"] == [None, None],
            f"{model}: wrong ranking input")
    code, stock = case["stock"]
    require(type(code) is int and code == 0 and stock["outcome"] == {"kind": "ok"}
            and stock["unchecked"] == [] and stock["trace"] == [],
            f"{model}: ordinary check must still satisfy State::finishes")
    require(stock.get("back_to") is None, f"{model}: empty ordinary trace cannot loop")
    code, record = case["answer"]
    require(type(code) is int and code == 0 and record["model"] == model,
            f"{model}: wrong projected answer")

    # Bind both copies to the separately recorded attempt, even if someone
    # changes the receipt and the result together.
    attempts = case["attempts"]
    require(isinstance(attempts, list) and attempts, f"{model}: missing rank attempt")
    request = attempts[0]["request"]
    require(isinstance(request, str) and re.fullmatch(r"[0-9a-f]{64}", request)
            and all(a["model"] == model and a["request"] == request for a in attempts),
            f"{model}: wrong rank request")
    selection = dict(model=model, fairness=3, properties=4, property_index=0, position=5, index=0,
                     property="finishes", eventuality="done", rank=rank, helper="advance")
    proof = dict(request=request, selection=selection, statement=f"RankingStatementV11.Eventually.{outcome}")
    receipt = dict(request=request, statement="SourceStatementV11.Claim", projected_rank=proof)
    scope = dict(omitted=[["fairness", 3], ["properties", 4], ["rankings", 5]], constraints=[], pending=[])
    expected = dict(status="verified-projected", semantics="v1.1", engine="finite",
                    receipt=receipt, projected_rank=proof, scope=scope)
    # Exact JSON distinguishes index 0 from false and rejects extra claims,
    # including a temporal failure attached to a failed decrease.
    require(json.dumps(record["result"], sort_keys=True) == json.dumps(expected, sort_keys=True),
            f"{model}: expected only the projected {rank} rank ({outcome}) with all three omissions")
    # Both three-state models replay a successful Source claim, even when
    # the rank fails. A proposal or failed progress search can follow it.
    final_audit(attempts, record["result"], {"whole"})
    return request


def validate_rank_pair(decreasing: dict, constant_rank: dict) -> None:
    """Both controls reach eventually(State::done). Only distance decreases."""
    source = Path(ENTRY).read_bytes()
    kernel = (CLI.parent / "v11/controls/ranking_eventually.spock").read_bytes()
    require(source == kernel.replace(b"model constant {", b"model constant_rank {"), "kernel fixture drift")
    digest = sha256(source).hexdigest()
    try:
        positive = _projected(decreasing, "decreasing", "distance", "Certified", digest)
        negative = _projected(constant_rank, "constant_rank", "flat", "Failed", digest)
    except (KeyError, TypeError, IndexError) as error:
        raise ValueError("malformed projected rank case") from error
    require(positive != negative, "distinct models cannot share a rank request")
