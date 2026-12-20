import IndexedRows
import ChunkPlan

namespace SourceSem.Chunks.Effects
open Lean Elab Tactic

/- A cheap proposal for bounded product states. Read the integers in
   record and table values in order. Ignoring shape and table keys here
   is safe only because indexedAt compares the entire successor. -/
mutual
def digit (base acc : Nat) : Val → Nat
  | .int z => base * acc + z.toNat
  | .record _ _ vs | .map _ vs => digits base acc vs
  | _ => acc
def digits (base acc : Nat) : Vals → Nat
  | .nil => acc
  | .cons v vs => digits base (digit base acc v) vs
end

def position : Val → Nat := digit 5 0

def proposal (g : Surface.Graph) : List Val :=
  (reach g "m" 1024).mergeSort fun a b => decide (position a ≤ position b)

/-- Keep the original start, concatenation and whole-suffix obligations.
    The index and widths may change costs but cannot relax coverage. -/
def certifyIndexed (g : Surface.Graph) (cover : List Val) (budget := 112)
    (key : Name := ``position) : TacticM Unit := do
  let widths := plan g "m" cover budget
  let k := mkCIdent key
  logInfo m!"{cover.length} states in {widths.size} chunks {widths.toList}"
  evalTactic (← `(tactic| refine finish (by decide +kernel) ?_))
  for n in widths.pop do
    let w := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic| refine prepend $w (indexedBlock $k:ident (by decide +kernel)) ?_))
  evalTactic (← `(tactic| exact indexedTail $k:ident (by decide +kernel)))

run_cmd audit ``checkedRows
run_cmd audit ``dense
run_cmd audit ``allChecks
end SourceSem.Chunks.Effects
