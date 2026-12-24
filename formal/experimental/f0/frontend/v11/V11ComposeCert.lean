import V11Compose
import V11HandleCert
import V11SpecializeCert
import V11RefineCert

/-!
# Certificates for the composed model

The checks are those of `V11Cert`, `V11ConstrainCert`, `V11StepCert` and `V11RefineCert` on what the normal form
reads as. `closes` asks for all of them on one set of states. No statement depends on this file.
-/

namespace F0.V11.Compose
open Surface (Graph)
open F0.Canonical (Coverage)

/-- The set covers every state within the constraints, no state in it fails, every step from it satisfies the
step properties, and every selected request holds on it. -/
def closes (c : RefineContext) (all : Tree) : Bool :=
  (if c.steps.context.constraints.isEmpty then
    c.steps.context.base.starts.all all.has && all.every (good c.steps.context.base all)
  else startsC c.steps.context all && all.every (goodC c.steps.context all)) &&
  all.every c.steps.heldAt && opensAll c && all.every (goodR c all)

theorem closes_sound {c : RefineContext} {all} (h : closes c all = true) : c.Safe := by
  simp only [closes, Bool.and_eq_true] at h
  obtain ⟨⟨⟨states, held⟩, first⟩, refines⟩ := h
  have both : c.steps.context.Safe ∧ ∀ v, c.steps.context.Within v → all.Mem v := by
    split at states
    · rename_i free
      simp only [Bool.and_eq_true] at states
      refine ⟨?_, inside states.1 states.2⟩
      unfold Context.Safe
      rw [List.isEmpty_iff.mp free]
      exact closed_safe states.1 states.2
    · simp only [Bool.and_eq_true] at states
      exact ⟨closedC states.1 states.2, insideC states.1 states.2⟩
  exact ⟨⟨both.1, StepContext.holds_tree both.2 held⟩, holds_tree both.2 first refines⟩

theorem safeQ {g : Graph} {m route} {scope : Coverage} {n c all} (bound : BoundQ g m route scope n c)
    (h : closes c all = true) : SafeQ g m route scope := ⟨n, c, bound, closes_sound h⟩

theorem stateQ {g : Graph} {m route} {scope : Coverage} {n c tr f} (bound : BoundQ g m route scope n c)
    (h : brokenC c.steps.context tr f = true) : ViolationQ g m route scope tr (.state f) := by
  simp only [brokenC, Bool.and_eq_true] at h
  exact ⟨n, c, bound, broken_sound h.2, h.1⟩

theorem stepQ {g : Graph} {m route} {scope : Coverage} {n c tr f} (bound : BoundQ g m route scope n c)
    (h : brokenS c.steps tr f = true) : ViolationQ g m route scope tr (.step f) :=
  ⟨n, c, bound, brokenS_sound h⟩

/-- `k` is the failure in the places of the normal form, and `f` in those of the source. -/
theorem refinementQ {g : Graph} {m route} {scope : Coverage} {n c tr k f} (bound : BoundQ g m route scope n c)
    (place : n.failure k = some f) (h : brokenR c tr k = true) : ViolationQ g m route scope tr (.refinement f) :=
  ⟨n, c, bound, k, place, brokenR_sound h⟩

/-- For a model that neither route reads. -/
theorem silentQ_of_steps {g : Graph} {m n} (h : compose g m = .ok n) (no : (readS n.graph m).toOption.isNone = true) :
    SilentQ g m := silentQ_of_unread h fun route => by
  cases e : readS n.graph m with
  | error => simp only [readR, e]; rfl
  | ok => rw [e] at no; cases no

end F0.V11.Compose
