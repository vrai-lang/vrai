import ContinuationSym
import ProgressHint

/-! Untrusted service certificates alongside the ordinary safety certificate. -/
namespace F0.V11.Sym.Make
open Lean Surface

private def continuation (g : Graph) (model : String) (_ : Nat) (job : Job) : IO (List (String × Json)) := do
  let some (_, f) := ContinuationStatementV11.declaration g model | return []
  let h := ContinuationStatementV11.shapeOnly job.h
  let c := job.c
  let fair := { job with
    c := { c with base := { c.base with prog := f.table } }
    h := { h with steps := f.table }
    phase := "edges"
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

def continuationMain (args : List String) : IO UInt32 :=
  let (adjust, args) := declaredArgs args
  writeWith id continuation args finiteRequests adjust

end F0.V11.Sym.Make
