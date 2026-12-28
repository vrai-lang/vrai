"""Generated laws enumerate the values inside a finite receiver."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def law_domains(exercise: Exercise) -> None:
    from exercise import SLOT

    source = "ci/language_pairs/first/law.spock"
    # For Off | On { hue: Hue } the two constructors have four values in
    # all. Ten inputs exceed one million. Counting constructor names would
    # include this false law and move idem out of slot 0.
    wide = "law wide(a: Self" + "".join(f", x{i}: Self" for i in range(9)) + ") { false }\n    "
    for declaration, binding, broken, count, extra in [
        ("struct Light { enabled: Bool, other: Bool }", "", "Light { enabled: false, other: false }", 4, ""),
        ("struct Light { bits: (Bool, Bool) }", "", "Light { bits: (false, false) }", 4, ""),
        ("type Light = | Off | On(Bool)", "", "Off", 3, ""),
        ("type Hue;\ntype Light = | Off | On { hue: Hue }", "type Hue = {red, green, blue};", "Off", 4, wide),
    ]:
        path = exercise.mutate(
            "law_domain.spock", source,
            ("trait Join", declaration + "\ntrait Join"),
            ("law idem", extra + "law idem"),
            ("model law_ok {", "model law_ok { " + binding),
            ("model law_bad {", "model law_bad { ..law_ok;"),
            ("impl Join for Bool", "impl Join for Light"),
            ("x: Bool) -> Bool { (self || x) != FLIP }",
             f"x: Light) -> Light {{ if FLIP {{ {broken} }} else {{ self }} }}"),
        )
        for model, status in [("law_ok_laws", "verified-full"), ("law_bad_laws", "refuted")]:
            stock = exercise.report(str(exercise.home / path), model)
            expected = (dict(kind="ok") if status == "verified-full"
                        else dict(kind="invariant", name="Laws::Join_idem_Light"))
            assert stock["outcome"] == expected and not stock["unchecked"], stock
            result = exercise.run(path, model, status, cwd=exercise.home, room=())
            if status == "verified-full":
                assert stock["distinct"] == count, stock
            else:
                assert result["failure"] == SLOT and result["states"] == len(stock["trace"]) == 1, result
                assert result["scope"] == dict(omitted=[], constraints=[], pending=[]), result
