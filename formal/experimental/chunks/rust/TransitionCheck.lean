import EffectRows
import CaptureIREq
import ChunkPlan

/- The key is a hint. Each candidate must equal the entire entry at the
   proposed index in BOTH covers. In particular, use structural IR equality
   including nominal ids, never the evaluator's comparison on records. -/
namespace SourceSem.Chunks.Rust

def matchOutputs (key : Val → Nat) (xs : List SpockIR.Val) (ys : List Val) :
    List SpockIR.Val → List Val → Bool
  | [], [] => true
  | u :: us, v :: vs =>
    decide (xs[key v]? = some u) && decide (ys[key v]? = some v) &&
      matchOutputs key xs ys us vs
  | _, _ => false

/-- Check multiplicities as well as correspondence. Only a clean source
    run and a successful IR evaluation can discharge this obligation. -/
def cleanStep (key : Val → Nat) (xs : List SpockIR.Val) (ys : List Val)
    (raw distinct : Nat) : SpockIR.M (List SpockIR.Val) → Run → Bool
  | .ok us, .done vs false =>
    matchOutputs key xs ys us vs && decide (vs.length = raw) &&
      decide ((dedup vs).length = distinct)
  | _, _ => false

def compareAt (key : Val → Nat) (g : Surface.Graph) (m : String) (p : SpockIR.Program)
    (xs : List SpockIR.Val) (ys : List Val) (raw distinct : Nat) :
    SpockIR.Val × Val → Bool :=
  match SpockIR.Ctx.load p, load g m with
  | .ok ir, .ready ctx _ =>
    fun (x,y) => cleanStep key xs ys raw distinct (ir.successors x) (step ctx y)
  | _, _ => fun _ => false

/-- A cut only splits the list of origins. Neither the comparison nor its
    destination inventory changes at a cut, including the final suffix. -/
def remainingSteps (f : SpockIR.Val × Val → Bool) (ps : List (SpockIR.Val × Val))
    (start : Nat) : Bool :=
  (ps.drop start).all f

theorem cutSteps {f : SpockIR.Val × Val → Bool} {ps : List (SpockIR.Val × Val)} {start : Nat} (width : Nat)
    (block : ((ps.drop start).take width).all f = true)
    (tail : remainingSteps f ps (start + width) = true) :
    remainingSteps f ps start = true := by
  unfold remainingSteps at *
  rw [← List.take_append_drop width (ps.drop start), List.all_append,
    List.drop_drop, block, tail, Bool.and_self]

open Lean Elab Tactic in
def certifySteps (g : Surface.Graph) (m : String) (cover : List Val) (budget := 112) :
    TacticM Unit := do
  let widths := plan g m cover budget
  logInfo m!"{cover.length} origins in {widths.size} chunks {widths.toList}"
  for n in widths.pop do
    let w := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic| refine cutSteps $w (by decide +kernel) ?_))
  evalTactic (← `(tactic| decide +kernel))

run_cmd audit ``cutSteps
end SourceSem.Chunks.Rust
