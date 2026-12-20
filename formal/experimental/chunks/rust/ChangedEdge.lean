import TransitionAgreement
import OrderRustClosure

namespace SourceSem.Chunks.Rust.Controls
open Fixtures
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

/-- A single argument mutation inside State::bump_right. Keep the first add
    and pass the valid Node value zero to the second, preserving its type. -/
private def changeSecond : SpockIR.Step → SpockIR.Step
  | .bind i a args (.let_ j f (.let_ k h
      (.bind r b [cell, .mk (.local_ _) t] rest))) =>
    .bind i a args (.let_ j f (.let_ k h
      (.bind r b [cell, .mk (.int 0) t] rest)))
  | step => step

def changed : SpockIR.Program :=
  { order.program with actions := order.program.actions.map fun a =>
      if a.name == "State::bump_right" then { a with body := changeSecond a.body } else a }

/-- Keep the original inventory literally. Layout, starts, complete
    source closure and generated checks all still pass. -/
theorem stillClosed :
    CapturedClosure initOrder "m" changed order.rows orderRows 625 :=
  consume ⟨⟨shared, by decide +kernel, order_paired⟩, order_agree.count,
    order_agree.nonempty, order_agree.distinct, by decide +kernel, order_agree.initialSource⟩
    order_closed (by decide +kernel)

theorem sameStart : plainStart initOrder "m" changed orderRows = true := by decide +kernel

/-- At a recorded origin, lose one actual destination and acquire a
    different recorded one. Both runs must succeed with the same counts. -/
def displaced (g : Surface.Graph) (m : String) (p : SpockIR.Program)
    (xs : List SpockIR.Val) (ys : List Val) (i j k : Nat) : Bool :=
  match layout g m p, SpockIR.Ctx.load p, load g m with
  | some l, .ok ir, .ready ctx _ =>
    match xs[i]?, ys[i]?, xs[j]?, ys[j]?, xs[k]?, ys[k]? with
    | some x, some y, some u, some v, some w, some z =>
      match ir.successors x, step ctx y with
      | .ok us, .done vs false =>
        decide (project l x = some y ∧ project l u = some v ∧ project l w = some z ∧
          us.any (fun a => decide (a = u)) = false ∧ v ∈ dedup vs ∧
          us.any (fun a => decide (a = w)) = true ∧ z ∉ dedup vs ∧
          us.length = vs.length ∧ (firstIR us).length = (dedup vs).length)
      | _, _ => false
    | _, _, _, _, _, _ => false
  | _, _, _ => false

theorem displacedRejects {g m p xs ys i j k n raw distinct}
    (h : displaced g m p xs ys i j k = true) :
    ¬ TransitionAgreement g m p xs ys n raw distinct := by
  intro agree
  obtain ⟨l, ir, ctx, decls, _, loaded, ready, _, _, _, _, _, all⟩ := agree.complete
  unfold displaced at h
  rw [decls, loaded, ready] at h
  dsimp only at h
  split at h
  · rename_i x y u v w z hx _ hu _ _ _
    split at h
    · rename_i us vs outputs done
      obtain ⟨xy, uv, _, lost, old, _⟩ := of_decide_eq_true h
      obtain ⟨_, _, atOrigin⟩ := all x (List.mem_of_getElem? hx) y xy
      have follows : Follows ctx y v := by rw [Follows, successors, done]; exact old
      have there := ((atOrigin.enabled u (List.mem_of_getElem? hu) v uv).mpr follows).1
      rw [Except.ok.inj (atOrigin.irRun.symm.trans outputs)] at there
      have present : us.any (fun a => decide (a = u)) = true :=
        List.any_eq_true.mpr ⟨u, there, decide_eq_true rfl⟩
      exact Bool.false_ne_true (lost.symm.trans present)
    · contradiction
  · contradiction

theorem changedDestinations :
    displaced initOrder "m" changed order.rows orderRows 0 2 25 = true := by decide +kernel

theorem differentRelation : ¬ TransitionAgreement initOrder "m" changed order.rows orderRows 625 6 5 :=
  displacedRejects changedDestinations

theorem changedRefused :
    remainingSteps (compareAt index initOrder "m" changed order.rows orderRows 6 5)
      (order.rows.zip orderRows) 0 = false := by decide +kernel

#print axioms stillClosed
#print axioms sameStart
#print axioms changedDestinations
#print axioms differentRelation
#print axioms changedRefused
run_cmd audit ``stillClosed
run_cmd audit ``sameStart
run_cmd audit ``changedDestinations
run_cmd audit ``differentRelation
run_cmd audit ``changedRefused
end SourceSem.Chunks.Rust.Controls
