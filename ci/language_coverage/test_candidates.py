"""Attack the actual pairs collected by one measurement. No second solver run."""
from copy import deepcopy
import json

from cases import HERE
from expansion import CANDIDATES
from inventory import require
from validate import ALL, outcome, unique


def controls(cases: dict) -> None:
    observations = []
    for key in sorted(CANDIDATES.keys() & cases.keys()):
        for i, (case, (entry, model)) in enumerate(zip(cases[key], ALL[key], strict=True)):
            args = entry, model, i == 1
            require(outcome(key, case, *args) == ("checked", ""), f"missing control for {key}")
            observations.append((key, args, case))

    require(observations, "no candidate controls")
    for key, args, case in observations:
        def reject(change, label):
            altered = deepcopy(case)
            change(altered["answer"][1]["result"], altered["attempts"])
            try:
                outcome(key, altered, *args)
            except (AssertionError, ValueError):
                return
            raise ValueError(f"{key} {args[1]} accepted {label}")

        def wrong_statement(result, attempts):
            other = "SourceStatementV11.Claim"
            if result["receipt"]["statement"] == other:
                other = "StepStatementV11.Claim"
            result["receipt"]["statement"] = attempts[-1]["statement"] = other

        def wrong_route(result, attempts):
            final = attempts[-1]
            final["route"] = "spans" if final["route"] == "whole" else "whole"

        def zero_digest(result, attempts):
            result["receipt"]["request"] = "0" * 64
            for a in attempts:
                a["request"] = "0" * 64

        reject(zero_digest, "absent request")
        reject(wrong_statement, "wrong audited statement")
        reject(wrong_route, "wrong proof route")
        reject(lambda r, a: a[-1].update(audit=True), "invalid audit count")
        reject(lambda r, a: a.append(dict(a[-1], status="unverified")), "nonfinal audit")
        reject(lambda r, a: a.insert(0, dict(a[-1], status="refuted")), "contradictory audit")
        result = case["answer"][1]["result"]
        if args[2]:
            reject(lambda r, a: r.update(failure="deadlock"), "different refutation")
        if "scope" in result:
            reject(lambda r, a: r["scope"].update(omitted=[["properties", 2]]), "omitted setting")
        if result.get("scope", {}).get("constraints"):
            name, position = result["scope"]["constraints"][0]
            wrong = 3 if position == 2 else 2
            reject(lambda r, a: r["scope"].update(constraints=[[name, wrong]]), "wrong constraint position")
        if "handlers" in result:
            reject(lambda r, a: r["handlers"][0].update(handler="Other"), "wrong handler")
        if "generated" in result.get("generics", {}):
            reject(lambda r, a: r["generics"].update(generated=[]), "missing callback")
        if "symmetry" in result:
            reject(lambda r, a: r["symmetry"].update(position=0), "wrong symmetry setting")
        if len(case["attempts"]) > 1 and case["attempts"][-2]["status"] == "verified-projected":
            reject(lambda r, a: a.pop(), "projection without final proof")
            reject(lambda r, a: a[-2].update(reason="-"), "unexplained projection")
        if "assumptions" in result:
            reject(lambda r, a: r["assumptions"][0].update(position=2), "wrong assumption")
        for part in ("hidden", "inductive", "step_properties"):
            if part in result:
                reject(lambda r, a: r[part].update(names=["other"]), "wrong declaration")
        if key == "setting.hidden":
            def change_trace(**fields):
                # A matching receipt can still describe the wrong fixture.
                def change(r, attempts):
                    r["trace"].update(fields)
                    r["receipt"]["trace"].update(fields)
                    if "hidden" in fields:
                        r["hidden"] = fields["hidden"]
                return change

            reject(lambda r, a: (r.pop("trace"), r["receipt"].pop("trace")), "bare hidden declaration")
            reject(lambda r, a: r.pop("trace"), "missing trace")
            reject(lambda r, a: r["receipt"].pop("trace"), "missing trace receipt")
            reject(lambda r, a: r["receipt"]["trace"].update(owners=[]), "mismatched trace receipt")
            reject(change_trace(owners=[["State::send", "test"], *result["trace"]["owners"][1:]]), "wrong owner")
            reject(change_trace(hidden=dict(position=4, names=["reset"])), "wrong hidden action")
            reject(change_trace(inputs=dict(position=5, names=[])), "unexpected inputs declaration")
            reject(change_trace(evidence="replayed"), "trace replay claim")
            reject(lambda r, a: r.update(step_properties=dict(position=2, names=["unit"])), "extra declaration")
        if "behavior" in result:
            if result["behavior"]["fairness"]:
                reject(lambda r, a: r["behavior"].update(fairness=[]), "missing fairness instance")
            else:
                reject(lambda r, a: r["behavior"].update(fairness=[dict(index=0, position=2, strong=False,
                                                                        names=[], values=[])]), "extra fairness")
            if args[2]:
                reject(lambda r, a: r["behavior"]["lasso"].update(states=[dict(n=0)]), "missing departure")
        if "fair" in result and args[2]:
            reject(lambda r, a: r["failure"]["fairnessFalse"].update(clause=1), "wrong fairness clause")
        if "fair_reach" in result:
            def change_proof(**fields):
                # Keep the receipt and failure consistent with the altered result.
                # A valid proof shape alone cannot identify the requested duty.
                def change(r, attempts):
                    r["fair_reach"].update(fields)
                    r["receipt"]["fair_reach"].update(fields)
                    if "property" in fields and "failure" in r:
                        r["failure"]["propertyFalse"] = fields["property"]
                return change

            proof = result["fair_reach"]
            other = {"within": 1} if proof["bound"] == "unbounded" else "unbounded"
            reject(change_proof(bound=other), "swapped fair bound")
            reject(change_proof(strong=[True]), "strong instead of weak fairness")
            reject(change_proof(strong=[], settings=[["properties", 4]]), "missing fairness")
            reject(change_proof(settings=[["fairness", 3], ["properties", 4]]), "wrong fairness position")
            reject(change_proof(holds=not proof["holds"]), "forged fair verdict")
            reject(change_proof(property=dict(position=4, index=1)), "wrong property index")
            reject(change_proof(property=dict(position=3, index=0),
                                settings=[["fairness", 2], ["properties", 3]]), "wrong property position")
            reject(lambda r, a: a[-1].update(replay=0), "missing replay")
            if args[2]:
                reject(lambda r, a: r.update(states=2), "extra trapped start")
                reject(lambda r, a: r.update(lasso=dict(states=[dict(n=0)], back=0)), "lasso for a trap")
                reject(lambda r, a: r["scope"].update(pending=[["properties", 4]]), "pending property")
            else:
                def safety_only(r, attempts):
                    del r["fair_reach"], r["receipt"]["fair_reach"]
                    r["receipt"]["statement"] = "SourceStatementV11.Claim"
                    r.update(engine="finite", status="verified-projected",
                             scope=dict(omitted=[["fairness", 2], ["properties", 4]], constraints=[], pending=[]))
                    attempts[-1].update(route="whole", statement=r["receipt"]["statement"], status=r["status"],
                                        reason="projected: no temporal or fair refinement certificate selected")

                reject(safety_only, "safety projection without fair reachability")
        for part in ("branching", "chances", "behavior", "temporal", "confined"):
            if part in result:
                reject(lambda r, a: r[part]["properties"][0].update(index=1), "wrong occurrence")
                reject(lambda r, a: r[part]["properties"][0].update(open=True), "open occurrence")
                reject(lambda r, a: r[part]["properties"][0].update(asks="past"), "wrong operator")
        for part in ("behavior", "fair", "temporal", "confined"):
            if "lasso" in result.get(part, {}):
                reject(lambda r, a: r[part]["lasso"].update(back=1), "changed back edge")
        for _, (_, other, _), donor in observations:
            if donor is not case:
                receipt = donor["answer"][1]["result"]["receipt"]
                reject(lambda r, a: r.update(receipt=receipt), f"receipt from {other}")


if __name__ == "__main__":
    controls(json.loads((HERE / "raw.json").read_text(), object_pairs_hook=unique)["cases"])
