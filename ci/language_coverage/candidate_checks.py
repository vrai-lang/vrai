"""Fixed expectations for single-duty exercises, never inputs to proof search."""
import sys

from expansion import CANDIDATES, PAIRS, SOURCES, files, fixture
from inventory import require
from validate import CORPUS, envelope

# The diagnostic script uses the same cases, expansion, run and validate modules.
sys.path.insert(0, str(PAIRS / "middle"))
try:
    from receipt_checks import audited, composed_invariant, exact, invariant, refinement
finally:
    sys.path.pop(0)


STEPS = {"steps_to", "setting.step_properties"}
CUTS = {"setting.constraints": "constraints", "setting.step_constraints": "step_constraints"}
HANDLERS = {"handler.binding", "TypeExprKind.AnyTrait"}
SEQUENCE_FUNCTIONS = {"method.seq.all", "method.seq.any", "method.seq.map"}
CHANCES = {"ProbabilityOp.AlmostSurely": "almost-surely", "ProbabilityOp.PositivelyAll": "positively-all",
           "ProbabilityOp.PositivelyExists": "positively-exists"}
ASSUMPTIONS = "model.assumptions_only"
INVARIANTS = {*CUTS, *HANDLERS, *SEQUENCE_FUNCTIONS, "setting.hidden", "setting.inductive", "TypeDef.Atoms", "TypeExprKind.Fn"}
BACK = {"BranchOp.Inevitably": 0, "setting.properties": 2, "fairness.strong": 0, "fairness.changes": 0,
        "setting.fairness": 0, "fairness.bound": 1, "refinement.fair": 0}


def trace(key: str) -> list[dict]:
    if key in HANDLERS:
        return [dict(counter=dict(n=n), last=n) for n in (0, 2)]
    if key == "TypeDef.Atoms":
        return [dict(occupied=seats) for seats in ([], ["window"], ["window", "aisle"])]
    if key == "refinement.fair":
        return [dict(done=False)]
    if key == ASSUMPTIONS:
        return []
    if key in CUTS:
        path = (0, 1, 2)
    elif key == "setting.properties":
        path = (0, 2, 0)
    elif key == "fairness.bound":
        path = (0, 1)
    elif key in ("BranchOp.Always", "BranchOp.Inevitably") or key in STEPS:
        path = (0, 2)
    elif CANDIDATES[key].file in ("last/paths", "last/chances") or key == "setting.fairness":
        path = (0,)
    else:
        path = (0, 2)
    return [dict(n=n) for n in path]


def ordinary(key: str, case: dict, broken: bool) -> list[dict]:
    code, stock = case["stock"]
    kind = "property"
    if key in STEPS or key == "ModelEntry.Refines":
        kind = "step_property"
    elif key == ASSUMPTIONS:
        kind = "assumption"
    elif key in INVARIANTS:
        kind = "invariant"
    expected = dict(kind=kind, name=CANDIDATES[key].duty) if broken else dict(kind="ok")
    exact([code, stock["outcome"], stock["unchecked"]], [int(broken), expected, []], "Rust disagreement")
    states = trace(key) if broken else []
    exact([step["state"] for step in stock["trace"]], states, "wrong Rust trace")
    exact(stock.get("back_to"), BACK.get(key) if broken else None, "wrong Rust loop")
    if broken and key == "setting.hidden":
        require(stock["trace"][1]["action"] == "State::send", "missing hidden action")
    return states


def composition(key: str, entry: str, model: str, broken: bool) -> dict:
    if key == "TypeExprKind.Fn":
        return dict(generics=dict(copies=[dict(function="apply", name="apply<>")], idle=[]))
    override = key == "handler.binding" and broken
    parts = dict(handlers=[dict(position=0, effect="Counter", handler="Double" if override else "Cell")])
    if key == "TypeExprKind.AnyTrait" or broken:
        owners = [("binding_ok", i) for i in range(4)]
        if broken:
            owners[0 if override else 2] = (model, 0)
        parts["imports"] = dict(items=[dict(file=entry, index=i) for i in range(11)], copies=[],
                                origins=[dict(entry=dict(file=entry, model=m, position=i)) for m, i in owners])
    return parts


def property_parts(key: str, result: dict, request: str, states: list[dict]) -> tuple[str, dict, dict]:
    position = 3 if key in CHANCES or key == "fairness.bound" else 2
    at = dict(position=position, index=0)
    prop = dict(**at, open=False, standing="selected")
    block = dict(properties=[prop], request=request)
    if key in CHANCES or CANDIDATES[key].file == "last/paths":
        part, statement = ("chances", "Prob") if key in CHANCES else ("branching", "Branch")
        asked, = result[part]["properties"]
        require(CORPUS["readable"](asked), "unreadable property")
        prop.update(asks=CHANCES.get(key, "branching"), standing=asked["standing"])
        if states:
            if key in ("BranchOp.Always", "BranchFormula.Implies"):
                block["failing"] = dict(path=states)
            elif key == "BranchOp.Inevitably":
                block["failing"] = dict(run=dict(states=states, back=0))
            else:
                block["failing"] = dict(start=states[0])
    else:
        part, statement = "temporal", "Temporal"
        if key in ("fairness.bound", "fairness.changes"):
            part, statement = "behavior", "Behavior"
            if key == "fairness.bound":
                clauses = [dict(index=0, names=["i"], position=2, strong=False, values=[i])
                           for i in ([1] if states else [1, 2])]
                views = []
            else:
                clauses = [dict(index=i, names=[], position=3, strong=bool(i), values=[]) for i in (0, 1)]
                views = [dict(position=3, index=1)]
            block.update(fairness=clauses, requests=[], vacant=[], views=views)
        if states:
            back = 0 if key in ("fairness.strong", "fairness.changes") else None
            block["lasso"] = dict(states=states, back=back)
    return statement, {part: block}, dict(propertyFalse=at)


def fair_refinement(request: str, broken: bool) -> tuple[dict, dict]:
    at = dict(position=2 if broken else 3, index=0)
    target = dict(**at, open=False, map=["State", "view"], standing="fair", spec=[fixture("first/target") + "#goal"])
    clause = dict(index=0, names=[], position=2, strong=False, values=[])
    owed = dict(**at, open=False, standing=dict(selected=[clause]))
    fair = dict(request=request, requests=[owed], fairness=[] if broken else [clause], vacant=[])
    if broken:
        fair["lasso"] = dict(states=[dict(done=False)], back=None)
    return dict(refinements=[target], fair=fair), dict(fairnessFalse=dict(**at, clause=0))


def check(key: str, case: dict, entry: str, model: str, broken: bool) -> None:
    exact(case["files"], {p: SOURCES[p] for p in files(entry)}, "changed exercise")
    states = ordinary(key, case, broken)
    result = envelope(case, entry, model)
    record = case["answer"][1]
    require(record["experimental"] is True and record["unsigned"] is True, "wrong profile flags")
    require("receipt" in result, f"{model} has no checked result")
    request = result["receipt"]["request"]
    require(isinstance(request, str) and request != "0" * 64, "missing request")
    if key in SEQUENCE_FUNCTIONS:
        invariant(case, entry, model, CANDIDATES[key].model, broken)
        return
    if key in HANDLERS or key == "TypeExprKind.Fn":
        composed_invariant(case, entry, model, broken, composition(key, entry, model, broken))
        return
    if key == "ModelEntry.Refines":
        target = dict(position=2, index=0, spec=["unit"], map=["State", "image"], standing="selected", open=False)
        failure = dict(refinementStep=dict(position=2, index=0)) if broken else None
        refinement(case, entry, model, target, failure)
        return
    if key in STEPS or key in ("setting.inductive", "setting.hidden"):
        field, position, name = {
            "setting.inductive": ("inductive", 2, "small"),
            "setting.hidden": ("hidden", 4, "send"),
        }.get(key, ("step_properties", 2, CANDIDATES[key].model))
        exact({p: result[p] for p in result.keys() & CORPUS["PARTS"].keys()},
              {field: dict(position=position, names=[name])}, "wrong declaration")
        claim, route, failure = ("Step", "edge", "stepPropertyFalse") if key in STEPS else ("Source", "spans", "predicateFalse")
        if not broken:
            require(result["engine"] == "induction" and result["receipt"].get("invariants") == "proposed", "wrong induction")
        audited(case, model, result, claim + "StatementV11.Claim", {route if broken else "proposed"},
                {failure: dict(slot=0)} if broken else None)
        return
    check_extended(key, case, model, result, request, states, broken)


def check_extended(key: str, case: dict, model: str, result: dict, request: str,
                   states: list[dict], broken: bool) -> None:
    """The middle suite's audited() covers one unrestricted, two-state counterexample.
    Here the duty may be stateless, constrained, or about a whole graph or a lasso.
    """
    expected = dict(semantics="v1.1", status="refuted" if broken else "verified-full")
    if key == ASSUMPTIONS:
        claim, route, failure = "Assume", "assumptions", {"false": 0}
        expected.update(status="assumptions-refuted" if broken else "assumptions-checked", omitted=[],
                        assumptions=[dict(index=0, name="positive", position=1)])
    else:
        expected["engine"] = "finite"
        if key in CUTS or key == "TypeDef.Atoms":
            claim, failure = "Source", dict(predicateFalse=dict(slot=0))
            if key in CUTS:
                route = "spansC" if broken else "whole"
                if not broken:
                    expected["status"] = "verified-full-constrained"
            elif broken:
                route = "spans"
            else:
                route = "proposed"
                expected["engine"] = "induction"
        elif key == "refinement.fair":
            claim, route = "FairRefine", "clause" if broken else "whole"
            parts, failure = fair_refinement(request, broken)
            expected.update(parts)
            # shaped() already checks a failed clause with clause_refutation.
            # requests() treats that diagnostic as ineligible for ledger admission.
            if not broken:
                CORPUS["requests"](result)
        else:
            claim, parts, failure = property_parts(key, result, request, states)
            route = "lasso" if broken and claim in ("Behavior", "Temporal") else "whole"
            expected.update(parts)
        if broken or key in CUTS:
            constraints = [[CUTS[key], 3]] if key in CUTS else []
            expected["scope"] = dict(constraints=constraints, omitted=[], pending=[])
        if broken:
            # Whole-graph refutations report the explored graph, not the length
            # of the ordinary witness. The detour and one-shot toss reach 0,1,2.
            if claim in ("Branch", "Prob"):
                three = {"BranchFormula.Implies", "BranchOp.PossiblyNext", "bounded.binary",
                         "bounded.possibly", "ProbabilityOp.AlmostSurely"}
                expected["states"] = 3 if key in three else 2
            else:
                expected["states"] = len(states)
    if broken:
        expected["failure"] = failure
    statement = claim + "StatementV11.Claim"
    expected["receipt"] = dict(request=request, statement=statement)
    if route == "proposed":
        expected["receipt"]["invariants"] = "proposed"
    exact(result, expected, "wrong claim, scope or witness")

    attempts = case["attempts"]
    require(attempts and all(a["request"] == request and a["model"] == model for a in attempts),
            "attempt for another request")
    # A constrained safety proposal may precede the final finite replay.
    # It must have reached the same conclusion about the same request.
    earlier = attempts[:-1]
    if key in CUTS and not broken and earlier and earlier[-1]["status"] != "unverified":
        proposal = earlier[-1]
        require(proposal["route"] == "proposed" and proposal["statement"] == statement
                and proposal["status"] == expected["status"] and proposal["reason"] == "-",
                "wrong constrained proposal")
        earlier = earlier[:-1]
    require(all(a["status"] == "unverified" for a in earlier), "multiple verdicts")
    require(all(type(a[k]) is int and a[k] > 0 for a in attempts[len(earlier):] for k in ("audit", "replay")),
            "missing audit or replay")
    final = attempts[-1]
    require(final["statement"] == statement and final["status"] == expected["status"]
            and final["route"] == route and final["reason"] == "-", "wrong final audit")
