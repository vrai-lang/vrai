"""Temporal search must preserve concrete state numbers and fairness marks."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def temporal_space(exercise: Exercise) -> None:
    import check

    job = exercise.home / "temporal-space"
    job.mkdir()
    graph = exercise.graph("formal/experimental/f0/frontend/v11/controls/temporal/cases.spock")
    (job / "graph.json").write_text(json.dumps(graph))
    (job / "Space.lean").write_text("""
import Select
open F0.V11 F0.V11.Search
#eval show IO Unit from do
  let g ← graphFile "graph.json"
  let .ok c := readT g "leads" | throw (.userError "leads")
  let [j] := c.judged | throw (.userError "property")
  let .closed vs := exploreR c.refined Select.replayable | throw (.userError "closure")
  let some s := Linear.spaceOf c vs | throw (.userError "space")
  let [zero, one, done] := s.states.toList | throw (.userError "expected three states")
  -- Weak narrow takes bit 0. Strong finish is disabled at 0 and 3
  -- (bit 2) and taken on 1 -> 3 (bit 3). Stutters come first.
  let edges : Linear.Out := #[#[(0, 4), (1, 5)], #[(1, 0), (0, 1), (2, 9)], #[(2, 5)]]
  for input in [vs, vs.reverse, [one, done, one, zero, done]] do
    let some t := Linear.spaceOf c input | throw (.userError "order or duplicate")
    unless t.next == edges && t.states.size == 3 &&
        [zero, one, done].map (t.number.get? ·) == [some 0, some 1, some 2] do
      throw (.userError "lost rank or fairness mark")
  let some empty := Linear.spaceOf c [] | throw (.userError "empty")
  unless empty.next.isEmpty && empty.number.isEmpty do throw (.userError "phantom edge")
  let some loop := Linear.spaceOf c [zero] (fun v => [v]) | throw (.userError "loop")
  unless loop.next == #[#[(0, 4), (0, 4)]] do throw (.userError "loop replaced stutter")
  if (Linear.spaceOf c [zero, done]).isSome then throw (.userError "missing successor")
  -- The index can be absent or have the right size and stale ranks.
  -- In both cases labels still follow the input positions.
  let swapped := (s.number.insert zero 1).insert one 0
  for index in [s.number, swapped, ∅] do
    let some (q, ids) := Linear.quotient { s with number := index } #[2, 1, 0] j 3
      | throw (.userError "quotient")
    unless ids == #[0, 1, 2] && [zero, one, done].map (q.number.get? ·) == [some 0, some 1, some 2] do
      throw (.userError "stale index")
  let twice := { s with states := s.states.push zero, next := s.next.push edges[0]! }
  let some (q, ids) := Linear.quotient twice #[0, 1, 2, 3] j 4 | throw (.userError "duplicate")
  unless ids == #[0, 1, 2, 3] && q.number.size == 3 && q.number.get? zero == some 3 do
    throw (.userError "lost last occurrence")
  let some ways := Linear.waysOf c s | throw (.userError "ways")
  -- Two copies of the trigger have the same choices. Only the
  -- trigger needs a row, since the reply is already true at done.
  let waiting := #[(0, 0), (1, 0), (2, 9)]
  let copies : Linear.Space := ⟨#[one, one, done], ∅, #[waiting, waiting, #[(2, 5)]]⟩
  let some (size, proof) := Linear.responseProduct c copies ways j j.form 3
    | throw (.userError "response")
  unless size == 2 do throw (.userError "duplicate formed a separate class")
  unless (proof.nodes.find one).isSome && (proof.nodes.find done).isNone do
    throw (.userError "incomplete expanded assignment")
""")
    check.compile_module(exercise.lean, exercise.lib, job, "Space")
