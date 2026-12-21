import B1SafetySlots

namespace B1.V1.Safety
open SourceSem

-- Keep the raw candidates (including repeated self-edges) and the
-- independent fault bit. The following proof uses only their emptiness
-- and bit, never the stuttering rule of reachability.
structure RowFacts (cs : Receiver.Columns) (ctx : Ctx) (v : Val) (m : Pipeline.Model) (w : TypedTLA.Val) : Prop where
  complete : Slots (preds ctx v) (m.invs.map (m.ev (Pipeline.Model.env w)))
  policy : ctx.frame.deadlock.enabled = m.deadlock
  action : Actions.Agrees cs ctx (step ctx v) (m.evA (Pipeline.Model.env w) m.next)

variable {cs : Receiver.Columns} {ctx : Ctx} {v : Val} {m : Pipeline.Model} {w : TypedTLA.Val}

private theorem firstMiss {ps : List Pred} {p : Pred → Bool}
    (holds : ∀ x ∈ ps, x = .verdict .holds) (miss : p (.verdict .holds) = false)
    (n : Nat) : firstIndex p n ps = none := by
  induction ps generalizing n with
  | nil => rfl
  | cons h t ih =>
    rw [firstIndex,holds h List.mem_cons_self,miss,ite_eq_right (by decide)]
    exact ih (fun x hx => holds x (List.mem_cons_of_mem _ hx)) _

theorem RowFacts.total (r : RowFacts cs ctx v m w) :
    ∃ answer, diagnose ctx v = .ok answer := by
  obtain ⟨_,_,src,_⟩ := r.action
  simp only [diagnose,src,r.complete.noGap]
  repeat' first | exact ⟨_,rfl⟩ | split

theorem RowFacts.fault (r : RowFacts cs ctx v m w) :
    diagnose ctx v = .ok (some .stepFault) ↔
      (m.evA (Pipeline.Model.env w) m.next).2 = true := by
  obtain ⟨_,_,src,_⟩ := r.action
  constructor
  · intro h
    cases diagnose_explains h with
    | stepFault _ hit _ => exact (Run.done.inj (src.symm.trans hit)).2
  · intro bad
    simp only [diagnose,src,r.complete.noGap,bad,ite_true]

theorem RowFacts.iff_local (r : RowFacts cs ctx v m w) :
    diagnose ctx v = .ok none ↔ m.Local w := by
  obtain ⟨rows,_,src,tgt⟩ := r.action
  have truth : (∀ x ∈ preds ctx v, x = .verdict .holds) ↔ m.Holds w := by
    rw [r.complete.clean]
    simp [Pipeline.Model.Holds]
  have live : ¬ (ctx.frame.deadlock.enabled = true ∧
      rows.map (Receiver.record ctx.frame.state.name.text) = []) ↔ m.NotDead w := by
    rw [Pipeline.Model.NotDead,r.policy,tgt]
    simp [not_and]
  constructor
  · intro ok
    cases diagnose_explains ok with
    | clean _ hit all enabled =>
      obtain ⟨ws,b⟩ := Run.done.inj (src.symm.trans hit)
      rw [← ws] at enabled
      exact ⟨b,truth.mp all,live.mp enabled⟩
  · rintro ⟨ok,holds,enabled⟩
    have all := truth.mpr holds
    have good := live.mpr enabled
    simp only [diagnose,src,r.complete.noGap,ok,Bool.false_eq_true,ite_false,
      firstMiss (p := (· == .verdict .faults)) all rfl,
      firstMiss (p := (· == .verdict .fails)) all rfl,good]

#print axioms RowFacts.total
#print axioms RowFacts.fault
#print axioms RowFacts.iff_local
end B1.V1.Safety
