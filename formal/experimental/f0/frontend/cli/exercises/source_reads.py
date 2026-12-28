"""A graph can change between two report reads in the same Lean process."""

from __future__ import annotations

from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def source_reads(exercise: Exercise) -> None:
    source = exercise.mutate("switch.spock", "formal/experimental/f0/frontend/cli/inductive.spock",
                             ("model only {", """model plain {
    init = State::init;
    next = State::next;
    invariants = [State::low];
}
model only {"""))
    job, _ = exercise.job("source-reads", source, "only", exercise.home, propose=False)
    (job / "ReadAgain.lean").write_text("""
import Report

#eval show IO Unit from do
  let first ← Report.source
  let some (_, before) ← Report.expanded | throw (.userError "missing declaration")
  unless before.names == ["valid"] do throw (.userError "unexpected invariant")
  IO.FS.writeFile "model" "bad_step"
  let some (_, other) ← Report.expanded | throw (.userError "missing second declaration")
  unless other.names == ["low"] do throw (.userError "ignored changed model")
  IO.FS.writeFile "model" "plain"
  if (← Report.expanded).isSome then throw (.userError "retained an unrelated inductive declaration")
  IO.FS.writeFile "model" "only"
  let some (_, again) ← Report.expanded | throw (.userError "lost first declaration")
  unless again.names == before.names do throw (.userError "stale model")
  -- Same length, same file, different predicate. Only the original changes.
  let text ← IO.FS.readFile "original.json"
  IO.FS.writeFile "original.json" (text.replace "valid" "alive")
  let some (_, after) ← Report.expanded | throw (.userError "lost declaration")
  unless after.names == ["alive"] && Surface.encGraph (← Report.source) == Surface.encGraph first do
    throw (.userError "stale or crossed graphs")
  IO.FS.writeFile "original.json" "{"
  if (← Report.expanded.toBaseIO).isOk then throw (.userError "ignored malformed original")
  IO.FS.removeFile "original.json"
  if (← Report.expanded).isSome then throw (.userError "ignored missing original")
  IO.FS.writeFile "graph.json" (text.replace "valid" "fresh")
  if Surface.encGraph (← Report.source) == Surface.encGraph first then
    throw (.userError "ignored changed graph")
  IO.FS.writeFile "graph.json" "{"
  if (← Report.source.toBaseIO).isOk then throw (.userError "ignored malformed graph")
  IO.FS.removeFile "graph.json"
  if (← Report.source.toBaseIO).isOk then throw (.userError "ignored missing graph")
""")
    check.compile_module(exercise.lean, exercise.lib, job, "ReadAgain")
