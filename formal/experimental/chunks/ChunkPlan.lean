import SemChunks
import Lean.Elab.Tactic.Basic
import Lean.Elab.Time
import Lean.Elab.Deriving.ToExpr
import Lean.Util.CollectAxioms

/- Adapted from F0029.Certificate.discharge (#553). Search, timing and
   the work estimate have no role in the statement checked by Lean. -/
namespace SourceSem.Chunks
open Lean Elab Tactic

deriving instance Lean.ToExpr for Val, Vals

/-- Charge for the diagnosis and each membership query. The budget
    never splits a state's checks and is not a proof of a memory bound. -/
def plan (g : Surface.Graph) (m : String) (cover : List Val) (budget : Nat) :
    Array Nat := Id.run do
  let .ready ctx _ := load g m | return #[]
  let mut widths := #[]
  let mut cost := 0
  let mut n := 0
  for v in cover do
    let work := 8 + (successors ctx v).length
    if n > 0 && cost + work > budget then
      widths := widths.push n
      n := 0
      cost := 0
    n := n + 1
    cost := cost + work
  return if n == 0 then widths else widths.push n

/-- Untrusted schedule. Discharge the whole residual suffix, even for
    a short or empty schedule. The first check also rejects load gaps. -/
def discharge (widths : Array Nat) : TacticM Unit := do
  evalTactic (← `(tactic| refine finish (by decide +kernel) ?_))
  for n in widths.pop do
    let w := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic| refine prepend $w (by decide +kernel) ?_))
  evalTactic (← `(tactic| decide +kernel))

def certify (g : Surface.Graph) (m : String) (cover : List Val) (budget := 112) :
    TacticM Unit := do
  let widths := plan g m cover budget
  logInfo m!"{cover.length} states in {widths.size} chunks {widths.toList}"
  discharge widths

/-- Diagnostic only. Count edges of the independent, deduplicated
    successor relation. Return none for a missing successor. -/
def edges (g : Surface.Graph) (m : String) (cover : List Val) (budget := 112) :
    Option (Nat × Nat) := do
  let .ready ctx _ := load g m | none
  let widths := plan g m cover budget
  let labels := widths.toList.zipIdx.flatMap fun (w,i) => List.replicate w i
  let mut total := 0
  let mut crossing := 0
  for (v,i) in cover.zipIdx do
    let origin ← labels[i]?
    for w in successors ctx v do
      let dest ← labels[cover.findIdx (· = w)]?
      total := total + 1
      if origin != dest then crossing := crossing + 1
  return (total, crossing)

def audit (name : Name) : Command.CommandElabM Unit := do
  for ax in ← Lean.collectAxioms name do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unapproved dependency {ax} in {name}"

run_cmd audit ``finish
run_cmd audit ``prepend
end SourceSem.Chunks
