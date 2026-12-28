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
