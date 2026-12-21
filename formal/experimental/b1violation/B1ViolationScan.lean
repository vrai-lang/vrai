import B1SafetyProduced
import FiniteVerdict

namespace B1.V1.Violation
open SourceSem F0029 Safety

-- Relate the scans with their running offsets. Pointwise agreement on
-- failed predicates alone would permit a later duplicate to be reported.
private theorem scan {ps rs} (s : Slots ps rs) {p : Pred → Bool} {t : TypedTLA.EvalRes → Bool}
    (agree : ∀ x ∈ ps, ∀ y, Production.observe x = some y → p x = t y) (n : Nat) :
    firstIndex p n ps = List.findIdx?.go t rs n := by
  induction ps generalizing rs n with
  | nil => cases rs <;> simp_all [Slots,firstIndex,List.findIdx?.go]
  | cons x xs ih =>
    cases rs with
    | nil => simp [Slots] at s
    | cons y ys =>
      simp only [Slots,List.map_cons,List.cons.injEq] at s
      rw [firstIndex,List.findIdx?.go,agree x List.mem_cons_self y s.1,
        ih s.2 (fun z m => agree z (List.mem_cons_of_mem _ m))]

private def err : TypedTLA.EvalRes → Bool
  | .ok (.bool _) => false
  | _ => true

private theorem faults {ps rs} (s : Slots ps rs) :
    rs.findIdx? err = firstIndex (· == .verdict .faults) 0 ps := by
  symm
  apply scan s
  intro x _ y eq
  cases x with
  | gap => contradiction
  | verdict b =>
    cases b <;> simp only [Production.observe,Option.some.injEq] at eq <;>
      subst y <;> rfl

-- Only after excluding *every* fault is a non-true observation a false slot.
private theorem negatives {ps rs} (s : Slots ps rs)
    (clean : firstIndex (· == .verdict .faults) 0 ps = none) :
    rs.findIdx? (!Pipeline.isTrue ·) = firstIndex (· == .verdict .fails) 0 ps := by
  symm
  apply scan s
  intro x m y eq
  have ok := firstIndex_none clean x m
  cases x with
  | gap => contradiction
  | verdict b =>
    cases b <;> simp only [Production.observe,Option.some.injEq] at eq <;>
      subst y <;> first | rfl | contradiction

variable {g : Surface.Graph} {name : String} {k : Machine.Checked g name}

def tag (k : Machine.Checked g name) (j : Nat) : Option Finite.Failure :=
  if j < k.source.index 0 then some .generated else
    let i := j - k.source.index 0
    k.source.frame.header.invs[i]?.map fun r => .invariant i j r.owner.text r.member.text

def convert (k : Machine.Checked g name) : Option Failure → Option Finite.Failure
  | none => none
  | some .stepFault => some .stepFault
  | some (.predicateFault i) => some (.predicateFault i)
  | some (.predicateFalse i) => tag k i
  | some .deadlock => some .deadlock

theorem compare {cs ctx v w why} (r : RowFacts cs ctx v k.model w)
    (answer : diagnose ctx v = .ok why) :
    Finite.diagnose k w = convert k why := by
  obtain ⟨rows,_,src,tgt⟩ := r.action
  simp only [diagnose,src,r.complete.noGap] at answer
  have eq := faults r.complete
  simp only [Finite.diagnose]
  erw [eq]
  cases stepBit : (k.model.evA (Pipeline.Model.env w) k.model.next).2 <;>
    simp only [stepBit,Bool.false_eq_true,ite_true,ite_false] at answer ⊢
  · cases hit : firstIndex (· == .verdict .faults) 0 (preds ctx v) <;>
      simp only [hit] at answer ⊢
    · rw [negatives r.complete hit]
      cases bad : firstIndex (· == .verdict .fails) 0 (preds ctx v) <;>
        simp only [bad] at answer ⊢
      · simp [r.policy,tgt] at answer ⊢
        split <;> rename_i h <;> simp [h] at answer <;> subst why <;> rfl
      · rename_i j
        cases answer
        rw [convert,tag]
        split
        · rfl
        · dsimp only
          cases k.source.frame.header.invs[j - k.source.index 0]? <;> rfl
    · cases answer; rfl
  · cases answer; rfl

#print axioms compare
end B1.V1.Violation
