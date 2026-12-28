import StandaloneFair
import FilterHint

/-! Untrusted service certificates alongside the ordinary safety certificate. -/
namespace F0.V11.Sym.Make
open Lean Surface

private def continuation (g : Graph) (model : String) (_ : Nat) (job : Job) : IO (List (String × Json)) := do
  let some (_, reading) := ContinuationStatementV11.read g model
    | throw (.userError "no standalone fairness")
  let f := reading.fairness
  let h := ContinuationStatementV11.shapeOnly job.h
  let c := job.c
  let fair := { job with
    c := { c with base := { c.base with prog := f.table } }
    h := { h with steps := f.table }
    phase := "edges"
    checks := none
    frames := ← IO.mkRef #[]
    known := ← IO.mkRef #[]
    failed := ← IO.mkRef none
    divided := ← IO.mkRef none }
  let goal := pairs₁ serveWeight (serving₁ c) fun _ => Progress.served c
  let mut parts := []
  for (l, i) in f.clauses.zipIdx do
    let t ← (acting goal (source c h) [] (budget + 1) [h.shape] (paired l.act)).run fair
    parts := parts ++ written serveWeight job.piece s!"serve{i}" t
  return ("clauses", toJson (f.clauses.map fun l => (l.strong, l.act))) :: parts

def standaloneMain : List String → IO UInt32
  | "continue" :: args => writeWith id continuation args
  | args => fairMain args

end F0.V11.Sym.Make
