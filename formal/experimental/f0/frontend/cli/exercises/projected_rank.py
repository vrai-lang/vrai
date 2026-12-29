"""A rank can fail on a reachable step even though the property holds."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def receipt_controls() -> None:
    """Also run directly under -OO. No assertion statement may guard acceptance."""
    import check

    digest = "ab" * 32
    selection = dict(model="decreasing", fairness=3, properties=4, property_index=0, position=5, index=0,
                     property="finishes", eventuality="done", rank="distance", helper="advance")
    scope = dict(omitted=[["fairness", 3], ["properties", 4], ["rankings", 5]], constraints=[], pending=[])
    proof = dict(request=digest, selection=selection, statement="RankingStatementV11.Eventually.Certified")
    check.projected_receipt(proof, digest, "decreasing", selection, scope)

    def refuse(changed: dict, settings: dict = scope) -> None:
        try:
            check.projected_receipt(changed, digest, "decreasing", selection, settings)
        except check.Refusal:
            return
        raise AssertionError(("accepted changed rank", changed, settings))

    for key, value in selection.items():
        refuse(dict(proof, selection={k: v for k, v in selection.items() if k != key}))
        refuse(dict(proof, selection={**selection, key: value + 1 if isinstance(value, int) else "other"}))
    refuse(dict(proof, selection=dict(selection, index=False)))
    refuse(dict(proof, selection=dict(selection, extra=0)))
    refuse(dict(proof, statement="RankingStatementV11.Claim"))
    refuse(dict(proof, request="cd" * 32))
    refuse(dict(proof, temporal=True))
    refuse(proof, dict(scope, omitted=scope["omitted"][:-1]))
    refuse(proof, dict(scope, pending=[1]))
    refuse(proof, dict(scope, constraints=[["constraints", 5]]))


def reachable_failure(exercise: Exercise) -> None:
    """Only 1 -> 2 fails. The property and its ranking occupy different list indices."""
    from exercise import CONSENT, ROOT
    from test_corpus import corpus

    source = ROOT / "formal/experimental/f0/frontend/v11/controls/ranking_eventually.spock"
    changed = exercise.home / "late-plateau.spock"
    text = source.read_text().replace("self.n < 2", "self.n < 3").replace("self.n == 2", "self.n == 3")
    changed.write_text(text + """
impl State {
    fn within(self) -> Bool { self.n <= 3 }
    fn starts(self) -> Bool { self.n == 0 }
    fn response() -> Temporal { leads_to(State::starts, State::done) }
    fn plateau(self) -> Int { if self.starts() { 2 } else { 1 } }
}
model second {
    ..decreasing;
    properties = [State::finishes, State::response];
    rankings = [ranking(State::response, [(State::distance, State::advance)]),
                ranking(State::finishes, [(State::plateau, State::advance)])];
    constraints = [State::within];
}
""")
    result = exercise.run(str(changed), "second", "verified-projected", CONSENT, keep_receipt=True)
    corpus["shaped"](result)
    proof = result["projected_rank"]
    if (proof["statement"] != "RankingStatementV11.Eventually.Failed"
            or proof["selection"] != dict(model="second", fairness=3, properties=4, property_index=0,
                                           position=5, index=1, property="finishes", eventuality="done",
                                           rank="plateau", helper="advance")
            or result["scope"]["constraints"] != [["constraints", 6]]):
        raise AssertionError(("wrong constrained rank", result))


def projected_rank(exercise: Exercise) -> None:
    from exercise import CONSENT, ROOT
    from test_corpus import corpus

    receipt_controls()
    source = ROOT / "formal/experimental/f0/frontend/v11/controls/ranking_eventually.spock"
    for model, rank, outcome in (("decreasing", "distance", "Certified"), ("constant", "flat", "Failed")):
        result = exercise.run(str(source), model, "verified-projected", CONSENT, keep_receipt=True)
        receipt = result.get("receipt", {})
        expected = dict(model=model, fairness=3, properties=4, property_index=0, position=5, index=0,
                        property="finishes", eventuality="done", rank=rank, helper="advance")
        proof = dict(request=receipt.get("request"), selection=expected,
                     statement=f"RankingStatementV11.Eventually.{outcome}")
        if (result.get("projected_rank") != proof or receipt.get("projected_rank") != proof
                or result["status"] != "verified-projected" or result["engine"] != "finite"
                or result["scope"] != dict(omitted=[["fairness", 3], ["properties", 4], ["rankings", 5]],
                                            constraints=[], pending=[])
                or {"temporal", "ranking", "failure", "grade"} & result.keys()):
            raise AssertionError(("missing or overstated projected ranking", result))
        want = dict(result["scope"], failure=None)
        if corpus["widened"]((str(source), model), want, result) != want:
            raise AssertionError(("rank changed ledger", result))
        for forged in (dict(result, status="verified-full"), dict(result, temporal={}),
                       dict(result, receipt={k: v for k, v in receipt.items() if k != "projected_rank"}),
                       dict(result, projected_rank=dict(proof, selection=dict(expected, rank="other")))):
            try:
                corpus["shaped"](forged)
            except AssertionError:
                continue
            raise AssertionError(("accepted forged projection", forged))

    exercise.tampered("failed decrease promoted to success", """
for owner in (result, result["receipt"]):
    owner["projected_rank"]["statement"] = "RankingStatementV11.Eventually.Certified"
""", "projected rank audit drift", str(source), "constant")
    exercise.tampered("dropped rank", """
for owner in (result, result["receipt"]):
    del owner["projected_rank"]
""", "projected rank audit drift", str(source), "decreasing")
    exercise.run(str(source), "decreasing", "unverified")

    pair = "ci/language_pairs/last/rank.spock"
    ok = exercise.run(pair, "ranked_ok", "verified-projected", CONSENT)
    if ok["projected_rank"]["selection"]["position"] != 6:
        raise AssertionError(ok)
    bad = exercise.run(pair, "ranked_bad", "refuted", CONSENT)
    if "projected_rank" in bad or "temporal" not in bad:
        raise AssertionError(("lost temporal counterexample", bad))
    reachable_failure(exercise)
