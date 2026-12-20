import RustSearch
import Lean.Elab.Tactic.Basic

/- #553. Adapted from SemChunks and ChunkPlan at 7e5c25050.
   Keep the entire source cover and IR graph fixed during all scans.
   Only the conjunction of per-row checks is partitioned. -/
namespace SourceSem.Chunks
open Surface

def startsIn (g : Graph) (m : String) (cover : List Val) : Bool :=
  match load g m with
  | .ready _ starts => starts.all (fun v => decide (v ∈ cover))
  | _ => false

def checkAt (g : Graph) (m : String) (cover : List Val) : Val → Bool :=
  match load g m with
  | .ready ctx _ => fun v =>
    (successors ctx v).all (fun w => decide (w ∈ cover)) &&
      decide (diagnose ctx v = .ok none)
  | _ => fun _ => false

theorem finish {g : Graph} {m : String} {cover : List Val}
    (initial : startsIn g m cover = true) (rows : cover.all (checkAt g m cover) = true) :
    checkSafe g m cover = true := by
  have eq : checkSafe g m cover = (startsIn g m cover && cover.all (checkAt g m cover)) := by
    unfold checkSafe startsIn checkAt
    cases load g m <;> simp [closedSafe]
  rw [eq, initial, rows]
  rfl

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

end SourceSem.Chunks

namespace F0029.RustSearch.Kernel
open Pipeline Pipeline.Lowering TypedTLA

theorem prefixAll {α : Type} {xs : List α} {p : α → Bool} (n : Nat)
    (left : (xs.take n).all p = true) (right : (xs.drop n).all p = true) :
    xs.all p = true := by
  rw [← List.take_append_drop n xs, List.all_append, left, right]
  rfl

open Certificate273 SpockIR in
theorem irCover {c : SpockIR.Ctx} {xs : List SpockIR.Val}
    (assumes : (c.prog.model.assumptions.all fun f => holds (IR.closedPred c f)) = true)
    (init : CertifiedRun.initial c = true)
    (starts : LeslieSim.allIdx ((oracle c).checkInit (graph c xs)) (oracle c).inits 0 = true)
    (nodes : (List.range (graph c xs).size).all ((oracle c).checkNode (graph c xs)) = true)
    (rows : xs.all (CertifiedRun.row c) = true) : CertifiedRun.cover c xs = .ok () := by
  have closed : closure c xs = true := by
    unfold closure LeslieSim.LiveOracle.safeOK
    rw [starts, nodes]
    rfl
  simp [CertifiedRun.cover, assumes, init, closed, rows]

private theorem unitOk {r : Except String Unit} (h : r = .ok ()) :
    checkedUnit r = .ok ⟨h⟩ := by subst r; rfl

private theorem someOk {α : Type} (why : String) {r : Option α} {x : α} (h : r = some x) :
    checkedSome why r = .ok ⟨x,h⟩ := by subst r; rfl

def rawRows : Answer → List SpockIR.Val
  | .closure xs | .invariant _ xs | .deadlock xs => xs

/-- Supply separate proofs to the original validator. Relate the cheap
    projection used by IR chunks to the exact F0020 input by load uniqueness. -/
theorem validates {p : Packet} {M : Model} {r : Result}
    (a : Inputs p M) (ir : {c // SpockIR.Ctx.load p.program = .ok c})
    (xs : List SpockIR.Val) (ss : List SourceSem.Val)
    (answer : p.answer = .closure xs) (result : r = .closure xs.length)
    (shape : xs ≠ [] ∧ xs.Nodup ∧ xs.length = p.distinct)
    (mapped : sourceRows p.program xs = some ss)
    (exactTree : (Tree.ofList (ordered (coreRows p.program xs))).toList =
      ordered (coreRows p.program xs))
    (core : Finite.accepts a.core (.closure (Tree.ofList (ordered (coreRows p.program xs)))) = true)
    (irOK : CertifiedRun.cover ir.val xs = .ok ())
    (source : SourceSem.checkSafe p.graph p.id.model ss = true) :
    RowEvidence p a p.answer r := by
  rw [answer, result]
  have hir : a.ir = ir.val := Except.ok.inj (a.loaded.symm.trans ir.property)
  have cover : CertifiedRun.cover a.ir xs = .ok () := hir.symm ▸ irOK
  have h : (validateRows p a (.closure xs)).toOption.map Subtype.val = some (.closure xs.length) := by
    simp only [validateRows, requireFact, dite_eq_left shape, unitOk cover, someOk _ mapped,
      dite_eq_left exactTree, dite_eq_left core, dite_eq_left source,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl
  cases e : validateRows p a (.closure xs) with
  | error => rw [e] at h; cases h
  | ok out =>
    rw [e] at h
    have eq : out.val = .closure xs.length := Option.some.inj h
    exact eq ▸ out.property

open Lean Elab Tactic

/-- Untrusted widths. Even a short or empty schedule leaves a final
    kernel obligation for the entire residual suffix. -/
def scanAll (widths : Array Nat) : TacticM Unit := do
  for n in widths.pop do
    let w := Syntax.mkNumLit (toString n)
    evalTactic (← `(tactic| refine prefixAll $w (by decide +kernel) ?_))
  evalTactic (← `(tactic| decide +kernel))

def dischargeScans (widths : Array Nat) : TacticM Unit := do
  evalTactic (← `(tactic|
    refine irCover (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ ?_))
  scanAll widths
  scanAll widths
  evalTactic (← `(tactic| refine SourceSem.Chunks.finish (by decide +kernel) ?_))
  scanAll widths

end F0029.RustSearch.Kernel
