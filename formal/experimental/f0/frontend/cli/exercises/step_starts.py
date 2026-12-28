"""Split a listed step initializer only when its raw starts survive compaction."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def step_starts(exercise: Exercise) -> None:
    import check
    from exercise import COUNTER

    text = COUNTER.format(step="self.credit", bound="self.credit < 1025")
    text = text.replace("    fn low", "    fn same(self, next: State) -> Bool { self.credit == next.credit }\n    fn low")
    text = text.replace("deadlock = false;", "step_properties = [State::same]; deadlock = false;")

    # Both closures have 1025 states. The last two choices are disabled
    # in one source and repeat earlier states in the other.
    for name, body in (
        ("filtered", "require n < 1025; State { credit: n }"),
        ("repeated", "State { credit: n % 1025 }"),
    ):
        source = f"{name}_starts.spock"
        exercise.place(source, text.replace("State { credit: 7 }", "any n in 0..1027 { " + body + " }"))
        job, _ = exercise.job(f"step-{name}", source, "counter", exercise.home, propose=False)
        # The automatic slice depth depends on elapsed time. Exercise the
        # actual cut calculation independently of the machine's speed.
        (job / "Starts.lean").write_text("""
import Select
open F0.V11
#eval show IO Unit from do
  let g ← graphFile "graph.json"
  let (plan, filters) ← IO.ofExcept (prepare g "counter")
  let .ok steps := readS g "counter" | throw (.userError "step context")
  let s : Select.Subject := { graph := g, model := "counter", plan, filters,
                              context := steps.context, steps := some steps }
  unless s.listing.isSome && s.context.base.starts.length == 1025 do
    throw (.userError "expected 1025 listed starts")
  IO.FS.writeFile "cuts.json" (Lean.toJson (Select.loadPieces s)).compress
""")
        check.compile_module(exercise.lean, exercise.lib, job, "Starts")
        cuts = json.loads((job / "cuts.json").read_bytes())
        if name == "filtered":
            assert cuts == [[512, 512], [512, 512], [3, 1]], cuts
        else:
            assert cuts is None, cuts
