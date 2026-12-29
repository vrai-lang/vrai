"""Fixed expectations for single-duty exercises, never inputs to proof search."""
from pathlib import Path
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
FAIR_REACH = {"BranchOp.PossiblyFair": "unbounded", "bounded.possibly_fair": {"within": 1}}
CUTS = {"setting.constraints": "constraints", "setting.step_constraints": "step_constraints"}
HANDLERS = {"handler.binding", "TypeExprKind.AnyTrait"}
CHANCES = {"ProbabilityOp.AlmostSurely": "almost-surely", "ProbabilityOp.PositivelyAll": "positively-all",
           "ProbabilityOp.PositivelyExists": "positively-exists"}
ASSUMPTIONS = "model.assumptions_only"
PLAIN = {"ExprKind.Int", "ExprKind.Atom", "ModelEntry.Atoms", "TraitKeyword.Trait", "function-constant",
         "generic-impl", "generic-struct", "generic-variant"}
CALLBACKS = {"method.seq.all", "method.seq.any", "method.seq.fold", "method.seq.map", "local-function"}
CELL_HANDLERS = {"ModelEntry.Type", "effect-handler", "Item.Interface", "TraitKeyword.Effect"}
COMPOSED = {*HANDLERS, *CALLBACKS, *CELL_HANDLERS, "TypeExprKind.Fn", "function-parameter"}
INVARIANTS = {*PLAIN, *COMPOSED, *CUTS, "setting.hidden", "setting.inductive", "TypeDef.Atoms",
              "pure-trait-law", "setting.symmetry"}
BACK = {"BranchOp.Inevitably": 0, "setting.properties": 2, "fairness.strong": 0, "fairness.changes": 0,
        "setting.fairness": 0, "fairness.bound": 1, "refinement.fair": 0, "constrained.property": 1}


def trace(key: str) -> list[dict]:
    if key == "ExprKind.Int":
        return [dict(n=0), dict(n=17)]
    if key == "ExprKind.Atom":
        return [dict(n="a"), dict(n="c")]
    if key == "pure-trait-law":
        return [{"case": {"Join_idem_Bool": False}}]
    if key == "effect-handler":
        return [dict(cell=dict(n=2), seen=n) for n in (0, 2)]
    if key == "ModelEntry.Type":
        return [dict(n=n, limit=dict(n=2)) for n in (0, 2)]
    if key == "Item.Interface":
        return [dict(cell=dict(last=0), result=0), dict(cell=dict(last=2), result=3)]
    if key == "TraitKeyword.Effect":
        return [dict(cell=dict(last=n), output=x) for n, x in ((0, 0), (2, 0), (2, 4))]
    if key in HANDLERS:
        return [dict(counter=dict(n=n), last=n) for n in (0, 2)]
    if key in ("TypeDef.Atoms", "setting.symmetry"):
        return [dict(occupied=seats) for seats in ([], ["window"], ["window", "aisle"])]
    if key == "refinement.fair":
        return [dict(done=False)]
    if key == ASSUMPTIONS:
        return []
    if key == "branch.deadline" or key in FAIR_REACH:
        path = (0,)
    elif key in CUTS or key == "refinement.constraint":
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
    if key in STEPS or key in ("Temporal.Step", "ModelEntry.Refines", "refinement.constraint"):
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


def inherited(entry: str, count: int, owners: list[tuple[str, int]]) -> dict:
    return dict(items=[dict(file=entry, index=i) for i in range(count)], copies=[],
                origins=[dict(entry=dict(file=entry, model=m, position=i)) for m, i in owners])


def composition(key: str, entry: str, model: str, broken: bool) -> dict:
    if key in CALLBACKS:
        names = ["Fn?0", "apply?0"]
        if key == "method.seq.fold":
            names.append("fold?0")
        return dict(generics=dict(copies=[], idle=[], generated=names))
    if key in CELL_HANDLERS:
        # The child overrides just one setting. Cell::increment and double
        # vary INPUT, while the other two fixtures change the handler itself.
        effect = "Limit" if key == "ModelEntry.Type" else "Cell"
        varying_input = key in ("Item.Interface", "TraitKeyword.Effect")
        handler = "Store" if varying_input else ("Two" if broken else "One")
        parts = dict(handlers=[dict(position=0, effect=effect, handler=handler)])
        if broken:
            owners = [(CANDIDATES[key].model + "_ok", i) for i in range(5 if varying_input else 4)]
            owners[1 if varying_input else 0] = (model, 0)
            parts["imports"] = inherited(entry, 8 if varying_input else 9, owners)
        return parts
    if key in ("TypeExprKind.Fn", "function-parameter"):
        return dict(generics=dict(copies=[dict(function="apply", name="apply<>")], idle=[]))
    override = key == "handler.binding" and broken
    parts = dict(handlers=[dict(position=0, effect="Counter", handler="Double" if override else "Cell")])
    if key == "TypeExprKind.AnyTrait" or broken:
        owners = [("binding_ok", i) for i in range(4)]
        if broken:
            owners[0 if override else 2] = (model, 0)
        parts["imports"] = inherited(entry, 11, owners)
    return parts


def property_parts(key: str, result: dict, request: str, states: list[dict]) -> tuple[str, dict, dict]:
    position = 3 if key in CHANCES or key == "fairness.bound" else 2
    at = dict(position=position, index=0)
    prop = dict(**at, open=False, standing="selected")
    block = dict(properties=[prop], request=request)
    if key in CHANCES or key == "branch.deadline" or CANDIDATES[key].file == "last/paths":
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
        if key in ("Temporal.Step", "fairness.bound", "fairness.changes"):
            part, statement = "behavior", "Behavior"
            if key == "Temporal.Step":
                clauses, views = [], []
            elif key == "fairness.bound":
                clauses = [dict(index=0, names=["i"], position=2, strong=False, values=[i])
                           for i in ([1] if states else [1, 2])]
                views = []
            else:
                clauses = [dict(index=i, names=[], position=3, strong=bool(i), values=[]) for i in (0, 1)]
                views = [dict(position=3, index=1)]
            block.update(fairness=clauses, requests=[], vacant=[], views=views)
        if states:
            back = 0 if key in ("fairness.strong", "fairness.changes") else None
            if key == "Temporal.Step":
                # The ordinary prefix ends at 2. The checked behavior may
                # stutter there or take the jump back to 0.
                back = result[part]["lasso"]["back"]
                require(back is None or (type(back) is int and back == 0), "wrong jump loop")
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
    if key in PLAIN:
        invariant(case, entry, model, CANDIDATES[key].duty, broken)
        return
    if key in COMPOSED and key != "TraitKeyword.Effect":
        composed_invariant(case, entry, model, broken, composition(key, entry, model, broken))
        return
    if key == "ModelEntry.Refines":
        target = dict(position=2, index=0, spec=["unit"], map=["State", "image"], standing="selected", open=False)
        failure = dict(refinementStep=dict(position=2, index=0)) if broken else None
        refinement(case, entry, model, target, failure)
        return
    if key in STEPS or key == "setting.inductive":
        field, name = ("step_properties", CANDIDATES[key].model) if key in STEPS else ("inductive", "small")
        exact({p: result[p] for p in result.keys() & CORPUS["PARTS"].keys()},
              {field: dict(position=2, names=[name])}, "wrong declaration")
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
        if key in CUTS or key in ("TypeDef.Atoms", "setting.hidden"):
            claim, failure = "Source", dict(predicateFalse=dict(slot=0))
            if key == "setting.hidden":
                expected["hidden"] = dict(position=4, names=["send"])
                expected["trace"] = dict(hidden=expected["hidden"], inputs=None, environment=None, log=None,
                                         owners=[["State::send", "environment"], ["State::reset", "test"],
                                                 ["State::line", "test"]], evidence="declaration only")
            if key in CUTS:
                route = "spansC" if broken else "whole"
            elif broken:
                route = "spans"
            else:
                route = "proposed"
                expected["engine"] = "induction"
        elif key == "pure-trait-law":
            claim, route, failure = "Source", "whole", dict(predicateFalse=dict(slot=0))
        elif key == "setting.symmetry":
            claim, route, failure = "Orbit", "orbit", dict(predicateFalse=dict(slot=0))
            expected["symmetry"] = dict(position=5, type="Seat")
            if not broken:
                expected["symmetry"]["states"] = 3
        elif key in FAIR_REACH:
            # Both graphs reach 1. A refutation traps the initial state,
            # since no hit can continue fairly on the parking graph.
            at = dict(position=4, index=0)
            claim, route, failure = "FairReach", "fair_reach", dict(propertyFalse=at)
            expected.update(engine="induction", fair_reach=dict(
                property=at, bound=FAIR_REACH[key], strong=[False],
                settings=[["fairness", 2], ["properties", 4]], holds=not broken))
        elif key == "TraitKeyword.Effect":
            # It takes two calls to observe the stored argument.
            claim, route = "Compose", "spansC" if broken else "whole"
            failure = dict(predicateFalse=dict(slot=0))
            expected.update(composition(key, fixture(CANDIDATES[key].file), model, broken))
        elif key == "constrained.property":
            claim, route = "Confined", "round" if broken else "whole"
            at = dict(position=3, index=0)
            failure = dict(propertyFalse=at)
            prop = dict(**at, open=False, standing=dict(selected=["live"]))
            expected["confined"] = dict(properties=[prop], request=request)
            if broken:
                expected["confined"]["lasso"] = dict(states=states, back=None)
        elif key == "refinement.constraint":
            claim, route = "Refine", "map" if broken else "whole"
            at = dict(position=3, index=0)
            failure = dict(refinementStep=at)
            expected["refinements"] = [dict(**at, open=False, standing="selected",
                                            spec=[fixture("first/limit") + "#goal"], map=["State", "project"])]
            CORPUS["requests"](result)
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
        constraints = [[CUTS[key], 3]] if key in CUTS else []
        if key in ("refinement.constraint", "constrained.property"):
            constraints = [["constraints", 2]]
        if constraints and not broken:
            expected["status"] = "verified-full-constrained"
        if broken or constraints:
            expected["scope"] = dict(constraints=constraints, omitted=[], pending=[])
        if broken:
            # Whole-graph refutations report the explored graph, not the length
            # of the ordinary witness. The detour and one-shot toss reach 0,1,2.
            if claim in ("Branch", "Prob"):
                three = {"BranchFormula.Implies", "BranchOp.PossiblyNext", "bounded.binary", "branch.deadline",
                         "bounded.possibly", "ProbabilityOp.AlmostSurely"}
                expected["states"] = 3 if key in three else 2
            else:
                expected["states"] = len(states)
    if broken:
        expected["failure"] = failure
    statement = claim + "StatementV11.Claim"
    if claim == "Compose" and "imports" in expected:
        statement = "ComposeStatementV11.ImportClaim"
    expected["receipt"] = dict(request=request, statement=statement)
    if claim == "FairReach":
        expected["receipt"]["fair_reach"] = expected["fair_reach"]
    if key == "setting.hidden":
        expected["receipt"]["trace"] = expected["trace"]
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
    if key in ("setting.symmetry", "refinement.constraint") and not broken and earlier:
        # A proposed safety proof may leave the target open. Only the final
        # orbit or refinement proof can discharge it.
        proposal = earlier[-1]
        if key == "setting.symmetry":
            setting = "symmetry@5"
            source = b"symmetry = [Seat];"
            reason = "no proof of symmetry under atom renaming"
        else:
            setting = "refines@3"
            source = b"refines = [limit::goal via State::project];"
            reason = f"refines@3 pending for {fixture('first/limit')}#goal via State::project"
        entry = fixture(CANDIDATES[key].file)
        start = Path(entry).read_bytes().index(source)
        detail = f"{start}..{start + len(source)} ({reason})"
        require(proposal["route"] == "proposed" and proposal["statement"] == "SourceStatementV11.Claim"
                and proposal["status"] == "verified-projected"
                and proposal["reason"] == f"projected: {setting} at {entry} bytes {detail}",
                "wrong preliminary projection")
        earlier = earlier[:-1]
    require(all(a["status"] == "unverified" for a in earlier), "multiple verdicts")
    require(all(type(a[k]) is int and a[k] > 0 for a in attempts[len(earlier):] for k in ("audit", "replay")),
            "missing audit or replay")
    final = attempts[-1]
    require(final["statement"] == statement and final["status"] == expected["status"]
            and final["route"] == route and final["reason"] == "-", "wrong final audit")
