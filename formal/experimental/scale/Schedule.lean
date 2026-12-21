import Chunks
import ScaleInput

namespace F0029.Indexed
open SpockIR Certificate273

/-- The planner has no proof role. A comparison collision can propose
    a bad index but cannot establish equality of values. -/
private def plan (c : Ctx) (xs : List Val) (width : Nat) :
    Table × List Addr × List (List (List Addr)) := Id.run do
  let t := (List.range ((xs.length + width - 1) / width)).map fun i =>
    (xs.drop (i * width)).take width
  let mut ix : Std.TreeMap Val Addr compare := {}
  for (block, i) in t.zipIdx do
    for (x, j) in block.zipIdx do
      ix := ix.insert x (i, j)
  let missing := (t.length, 0)
  let addresses := fun ys : List Val => ys.map fun y => (ix.get? y).getD missing
  return (t, addresses (oracle c).inits,
    t.map fun block => block.map fun x => addresses ((oracle c).succ x))

/-- Quote the original decoder output separately from the three untrusted
    planner fields. No compiled evaluator answer is used as a proof. -/
elab "indexedIR%" width:num : term => do
  let (p, xs) ← RustSearch.Scale.readIR
  let .ok c := Ctx.load p | throwError "could not load IR"
  unless width.getNat > 0 do throwError "empty block"
  let (t, starts, hints) := plan c xs width.getNat
  return Lean.mkApp5 (Lean.mkConst ``Proposal.mk) (Lean.toExpr p) (Lean.toExpr xs)
    (Lean.toExpr t) (Lean.toExpr starts) (Lean.toExpr hints)

-- Timing control only. No assembly theorem consumes this result.
def localOnly (d : Proposal) (i : Nat) : Bool :=
  match Ctx.load d.program, d.table[i]? with
  | .ok c, some xs => xs.all (CertifiedRun.row c)
  | _, _ => false

def mark (label : String) : IO Unit := do
  IO.FS.withFile "markers" .append fun f => do f.putStrLn s!"{label} {← IO.monoNanosNow}"

end F0029.Indexed
