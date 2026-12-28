"""Pure methods and automatically generated finite law models."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def pure_declarations(exercise: Exercise) -> None:
    from exercise import SLOT

    methods = "ci/language_pairs/first/trait_call.spock"
    laws = "ci/language_pairs/first/law.spock"
    for source, good, bad, duty in [
        (methods, "trait_call_ok", "trait_call_bad", "State::safe"),
        (laws, "law_ok_laws", "law_bad_laws", "Laws::Join_idem_Bool"),
    ]:
        assert exercise.report(source, good)["outcome"] == {"kind": "ok"}
        exercise.run(source, good, "verified-full", room=())
        stock = exercise.report(source, bad)
        assert stock["outcome"] == {"kind": "invariant", "name": duty}, stock
        result = exercise.run(source, bad, "refuted", room=())
        assert result["failure"] == SLOT and result["states"] == len(stock["trace"]), result

    # The first law holds everywhere. Only the second law at false can fail.
    ordered = exercise.mutate(
        "ordered.spock", laws,
        ("law idem", "law refl(a: Self) { a == a } law idem"),
        ("(self || x) != FLIP", "self || x || FLIP"),
    )
    for model, status in [("law_ok_laws", "verified-full"), ("law_bad_laws", "refuted")]:
        stock = exercise.report(str(exercise.home / ordered), model)
        result = exercise.run(ordered, model, status, cwd=exercise.home, room=())
        if status == "verified-full":
            assert stock["outcome"] == {"kind": "ok"}, stock
        else:
            assert stock["outcome"] == {"kind": "invariant", "name": "Laws::Join_idem_Bool"}, stock
            assert result["failure"] == {"predicateFalse": {"slot": 1}}, result

    # Either the declaration or the inherited model binding gives the size.
    for declaration, binding in [
        ("type Shade = | Dark | Light", ""),
        ("type Shade;", "type Shade = {dark, light};"),
    ]:
        path = exercise.mutate(
            "domain.spock", laws,
            ("trait Join", declaration + "\ntrait Join"),
            ("a.join(a) == a", "(a.join(a) == a) != FLIP"),
            ("impl Join for Bool {\n    fn join(self, x: Bool) -> Bool { (self || x) != FLIP }",
             "impl Join for Shade {\n    fn join(self, x: Shade) -> Shade { self }"),
            ("model law_ok {", "model law_ok { " + binding),
            ("model law_bad {", "model law_bad { ..law_ok;"),
        )
        for model, status in [("law_ok_laws", "verified-full"), ("law_bad_laws", "refuted")]:
            stock = exercise.report(str(exercise.home / path), model)
            result = exercise.run(path, model, status, cwd=exercise.home, room=())
            if status == "verified-full":
                assert stock["outcome"] == {"kind": "ok"}, stock
            else:
                assert stock["outcome"] == {"kind": "invariant", "name": "Laws::Join_idem_Shade"}, stock
                assert result["failure"] == SLOT, result

    # An index supplied by the caller cannot add or reorder the generated models.
    graph = exercise.graph(laws)
    for models in [graph["models"][::-1], graph["models"] + ["made_up_laws"]]:
        result = exercise.finite(dict(graph=dict(graph, models=models), model="law_ok_laws",
                                      consent=False, limit=10000))
        assert result["status"] == "unverified" and "law model index" in result["reason"], result

    for old, new in [
        ("-> Int;", "-> Bool;"),
        ("trait Lift", "effect Lift"),
        ("impl Lift for Int", "impl Lift for Int { fn lift(self) -> Int { 0 } } impl Lift for Int"),
    ]:
        path = exercise.mutate("invalid_trait.spock", methods, (old, new))
        result = exercise.finite(dict(graph=exercise.graph(path, exercise.home), model="trait_call_ok",
                                      consent=False, limit=10000))
        assert result["status"] == "unverified", (new, result)

    # A spurious suffix, a collision and a law over an infinite input type
    # must not select a generated invariant.
    for change in [
        ("law idem(a: Self) { a.join(a) == a }", ""),
        # Twenty Boolean inputs exceed the law input limit.
        ("idem(a: Self)", "idem(a: Self" + "".join(f", x{i}: Self" for i in range(19)) + ")"),
        ("model law_bad", "model law_ok_laws { const FLIP = false; } model law_bad"),
        ("impl Join for Bool {\n    fn join(self, x: Bool) -> Bool { (self || x) != FLIP }",
         "impl Join for Int {\n    fn join(self, x: Int) -> Int { self + x }"),
    ]:
        path = exercise.mutate("no_laws.spock", laws, change)
        altered = exercise.graph(path, exercise.home)
        result = exercise.finite(dict(graph=dict(altered, models=graph["models"]), model="law_ok_laws",
                                      consent=False, limit=10000))
        assert result["status"] == "unverified", (change, result)
