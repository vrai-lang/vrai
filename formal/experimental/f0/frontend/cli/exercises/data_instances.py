"""Closed record, method and variant applications in the source reader."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def data_instances(exercise: Exercise) -> None:
    from exercise import ROOT, SLOT

    pairs = "ci/language_pairs/first"

    def check_pair(stem: str, path: str, *, modified: bool = False) -> None:
        cwd = exercise.home if modified else ROOT
        for suffix, expected in [("ok", "verified-full"), ("bad", "refuted")]:
            model = f"{stem}_{suffix}"
            ordinary = exercise.report(str(cwd / path), model)
            assert not ordinary["unchecked"], ordinary
            if suffix == "ok":
                assert ordinary["outcome"] == {"kind": "ok"}, ordinary
            else:
                assert ordinary["outcome"] == {"kind": "invariant", "name": "State::safe"}, ordinary
                assert [step["state"]["n"] for step in ordinary["trace"]] == [0, 2], ordinary
            result = exercise.run(path, model, expected, cwd=cwd, room=())
            if suffix == "bad":
                assert result["failure"] == SLOT and result["states"] == 2, result

    for stem in ("generic_record", "generic_method", "generic_sum"):
        check_pair(stem, f"{pairs}/{stem}.spock")

    # Same declaration, two simultaneous instances. Keep the local annotation
    # in get so that specializing only its signature cannot pass.
    for stem, edits in [
        ("generic_record", [("Pair::<Bool, Int>", "let p: Pair<Int, Bool> = Pair { first: 0, second: true }; "
                                                 "p.second && Pair::<Bool, Int>")]),
        ("generic_method", [("self.value", "let x: T = self.value; x"),
                            ("Box::<Int>", "Box::<Bool> { value: true }.get() && Box::<Int>")]),
        ("generic_sum", [("let v:", "let b: Reading<Bool> = Missing; "
                                    "let check = match b { Sample(x) => x, Missing => true }; let v:"),
                         ("x <= 1", "check && x <= 1")]),
    ]:
        path = exercise.mutate(f"{stem}_mixed.spock", f"{pairs}/{stem}.spock", *edits)
        check_pair(stem, path, modified=True)

    # Exercise the reader directly even if ordinary type checking refuses first.
    for stem, old, new in [
        ("generic_record", "Bool, Int", "Int"),
        ("generic_record", "Bool, Int", "Int, Bool"),
        ("generic_record", "Pair::<Bool, Int> { first: false, second: self.n }.",
         "let p: Pair<Int, Bool> = Pair::<Bool, Int> { first: false, second: self.n }; p."),
        ("generic_method", "Box::<Int>", "Box::<Bool>"),
        ("generic_method", "impl<T> Box<T> { fn get(self) -> T", "impl Box<Bool> { fn get(self) -> Bool"),
        ("generic_sum", "Sample(self.n)", "Sample(true)"),
        # A different application in scope must not supply the type of Missing.
        ("generic_sum", "let v: Reading<Int> = Sample(self.n)",
         "let known: Reading<Int> = Sample(self.n); let v = Missing"),
        ("generic_sum", "let v: Reading<Int> = Sample(self.n)",
         "let known: Reading<Bool> = Missing; let v: Reading<Int> = known"),
        ("generic_sum", "let v: Reading<Int> = Sample(self.n)", "let v = Missing"),
    ]:
        path = exercise.mutate("bad_instance.spock", f"{pairs}/{stem}.spock", (old, new))
        graph = exercise.graph(path, exercise.home)
        result = exercise.finite(dict(graph=graph, model=f"{stem}_ok", consent=False, limit=10000))
        assert result["status"] == "unverified", (new, result)
