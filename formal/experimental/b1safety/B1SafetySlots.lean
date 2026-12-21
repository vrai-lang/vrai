import ProductionPlan
import SemVerdict

namespace B1.V1.Safety
open SourceSem

-- Both sides use the full physical list. No partial lookups, filtering,
-- reversal, or name-based identification of repeated requests.
def Slots (ps : List Pred) (rs : List TypedTLA.EvalRes) :=
  ps.map Production.observe = rs.map some

variable {ps : List Pred} {rs : List TypedTLA.EvalRes}

theorem Slots.noGap (a : Slots ps rs) : ps.find? isGap = none := by
  apply List.find?_eq_none.mpr
  intro p m
  have present := List.mem_map_of_mem (f := Production.observe) m
  rw [show ps.map Production.observe = _ from a] at present
  obtain ⟨v,_,vEq⟩ := List.mem_map.mp present
  cases p with
  | verdict _ => simp [isGap]
  | gap _ => contradiction

-- These are equivalences even out of bounds, where neither list has
-- an element. In bounds they distinguish a fault from a false result.
theorem Slots.atIndex (a : Slots ps rs) (i : Nat) :
    (ps[i]? = some (.verdict .holds) ↔ rs[i]? = some (.ok (.bool true))) ∧
    (ps[i]? = some (.verdict .fails) ↔ rs[i]? = some (.ok (.bool false))) ∧
    (ps[i]? = some (.verdict .faults) ↔ rs[i]? = some .err) := by
  have e := congrArg (fun xs => xs[i]?) (show ps.map Production.observe = rs.map some from a)
  simp only [List.getElem?_map] at e
  cases h : ps[i]? with
  | none =>
    rw [h] at e
    cases r : rs[i]? <;> rw [r] at e <;> first | contradiction | simp
  | some p =>
    rw [h] at e
    cases r : rs[i]? with
    | none => rw [r] at e; contradiction
    | some v =>
      rw [r] at e
      have eq : Production.observe p = some v := Option.some.inj e
      cases p with
      | gap _ => contradiction
      | verdict b => cases b <;> simp [Production.observe] at eq <;> subst v <;> simp

theorem Slots.clean (a : Slots ps rs) :
    (∀ p ∈ ps, p = .verdict .holds) ↔ ∀ r ∈ rs, r = .ok (.bool true) := by
  constructor
  · intro ok r m
    have mem := List.mem_map_of_mem (f := some) m
    rw [← show ps.map Production.observe = _ from a] at mem
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp mem
    rw [ok p hp] at eq
    exact (Option.some.inj eq).symm
  · intro ok p m
    have mem := List.mem_map_of_mem (f := Production.observe) m
    rw [show ps.map Production.observe = _ from a] at mem
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
    rw [ok r hr] at eq
    cases p with
    | gap _ => contradiction
    | verdict b => cases b <;> first | rfl | contradiction

#print axioms Slots.noGap
#print axioms Slots.atIndex
#print axioms Slots.clean
end B1.V1.Safety
