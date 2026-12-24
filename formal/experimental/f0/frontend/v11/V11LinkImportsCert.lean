import V11LinkImportsDuty
import V11ComposeCert

/-!
# Certificates for sources with imports

The checks are those of `V11ComposeCert` on the one file. No statement depends on this file.
-/

namespace F0.V11.Import
open Surface (Graph)
open F0.Canonical (Coverage)
open F0.V11.Compose

/-- The set covers every state within the constraints, and request `r` holds on it but for fairness. -/
def owed (c : RefineContext) (r : Refined) (all : Tree) : Bool :=
  let one : RefineContext := { c with refined := [r] }
  (if c.steps.context.constraints.isEmpty then
    c.steps.context.base.starts.all all.has && all.every (good c.steps.context.base all)
  else startsC c.steps.context all && all.every (goodC c.steps.context all)) &&
  opensAll one && all.every (goodR one all)

theorem owed_inside {c : RefineContext} {r all} (h : owed c r all = true) :
    ∀ v, c.steps.context.Within v → all.Mem v := by
  simp only [owed, Bool.and_eq_true] at h
  obtain ⟨⟨states, _⟩, _⟩ := h
  split at states
  · simp only [Bool.and_eq_true] at states
    exact inside states.1 states.2
  · simp only [Bool.and_eq_true] at states
    exact insideC states.1 states.2

theorem owed_sound {c : RefineContext} {r all} (h : owed c r all = true) : r.Holds c.steps := by
  have cover := owed_inside h
  simp only [owed, Bool.and_eq_true] at h
  exact holds_tree (c := { c with refined := [r] }) cover h.1.2 h.2 r List.mem_cons_self

theorem owes {g : Graph} {m k f n c scope j d all} (flat : flatten g m = .ok f)
    (bound : BoundQ f.graph m .finite scope n c) (place : n.request j = some k)
    (fair : (j, .fair) ∈ c.standings) (is : duty n.graph m j = some d) (h : owed c d.refined all = true) :
    Owes g m k := ⟨f, n, c, scope, j, d, flat, bound, place, fair, is, owed_sound h⟩

theorem ne_of_same {a b : V} (h : a.same b = false) : a ≠ b := fun e => by
  rw [same_iff.mpr e] at h
  cases h

def Duty.follows (d : Duty) (a b : String) (v : V) : Bool :=
  match d.refined.imageOf v with
  | .ok image => match d.act d.owner a v, d.act d.request.target b image with
    | .ok ws, .ok us => (us.all (·.same image) || !ws.isEmpty) && ws.all fun w =>
        match d.refined.imageOf w with
        | .ok u => mem u us && !u.same image
        | _ => false
    | _, _ => false
  | _ => false

theorem Duty.follows_sound {d : Duty} {a b v} (h : d.follows a b v = true) : d.Follows a b v := by
  unfold Duty.follows at h
  split at h <;> try contradiction
  rename_i image e
  split at h <;> try contradiction
  rename_i ws us acts specs
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  refine ⟨image, ws, us, e, acts, specs, ?_, fun w mw => ?_⟩
  · rintro ⟨u, mu, no⟩ rfl
    rcases h.1 with same | some_
    · exact no (same_iff.mp (same u mu))
    · cases some_
  · have k := h.2 w mw
    split at k
    · rename_i u is
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
      exact ⟨u, mem_iff.mp k.1, is, ne_of_same k.2⟩
    · cases k

/-- So it is at every state within the constraints. -/
theorem follows_within {c : RefineContext} {d : Duty} {r all a b} (h : owed c r all = true)
    (each : all.every (d.follows a b) = true) : ∀ v, c.steps.context.Within v → d.Follows a b v :=
  fun v inside => Duty.follows_sound (Tree.every_mem each (owed_inside h v inside))

def Duty.waits (d : Duty) (a b : String) (v : V) : Bool :=
  match d.refined.imageOf v with
  | .ok image => match d.act d.owner a v, d.act d.request.target b image with
    | .ok (w :: _), .ok (u :: us) => !w.same v && (u :: us).all fun x => !x.same image
    | _, _ => false
  | _ => false

theorem Duty.waits_sound {d : Duty} {a b v} (h : d.waits a b v = true) : d.Waits a b v := by
  unfold Duty.waits at h
  split at h <;> try contradiction
  rename_i image e
  split at h <;> try contradiction
  rename_i w ws u us acts specs
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  exact ⟨image, w, ws, u, us, e, acts, ne_of_same h.1, specs, fun x mx => ne_of_same (h.2 x mx)⟩

end F0.V11.Import
