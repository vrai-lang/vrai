"""Callbacks applied in place leave the handler or imports as the composition evidence."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def inline_callbacks(exercise: Exercise) -> None:
    from exercise import SLOT
    from test_corpus import corpus

    source = "formal/experimental/f0/frontend/cli/type_instance.spock"
    local = exercise.mutate(
        "inline_local.spock", source,
        ("seen: Int }", "seen: Int, value: Result<Int, Int> }"),
        ("seen: 0 }", "seen: 0, value: Ok(1) }"),
        ("self.seen <= 1", """
        let table = {1 -> 2};
        table.all(fn(k: Int, v: Int) { k < v }) && table.any(fn(k: Int, v: Int) { k == 1 }) &&
        {1}.map(fn(x: Int) { x + 1 }) == {2} &&
        self.value.map(fn(x: Int) { x }) == self.value &&
        Some(self.seen).map(fn(x: Int) { x <= 1 }) == Some(true)
   """),
    )
    bindings, client = (exercise.home / local).read_text().split("struct State")
    (exercise.home / "ticks.spock").write_text(bindings)
    imported = "inline_imported.spock"
    (exercise.home / imported).write_text("use ticks::{Counter, Cell};\nstruct State" + client)
    for path, prefix in ((local, ""), (imported, "ticks::")):
        for model, status in (("unit_tick", "verified-full"), ("double_tick", "refuted")):
            stock = exercise.report(str(exercise.home / path), model)
            expected = dict(kind="ok") if model == "unit_tick" else dict(kind="invariant", name="State::small")
            assert stock["outcome"] == expected, stock
            result = exercise.run(path, model, status, cwd=exercise.home, room=(), keep_receipt=True)
            corpus["shaped"](result)
            assert result["handlers"] == [dict(position=0, effect=prefix + "Counter", handler=prefix + "Cell")], result
            assert "generics" not in result, result
            if path == imported:
                assert result["imports"]["items"], result
            if status == "refuted":
                assert result["failure"] == SLOT and result["states"] == len(stock["trace"]) == 2, result
