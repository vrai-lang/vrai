import SourceStatementV11

/-! What no claim can say. Each theorem speaks of every certificate at once, because it starts from
the claim itself. The controls apply them to sources whose settings a report could misstate. -/

namespace SourceStatementV11.Refusals
open Surface F0.V11
open F0.Loading (Pending)
open SourceDraft (Setting Scope omitted)

variable {g : Graph} {m : String} {scope : Scope} {ks : List Setting} {pending : List Pending}
  {out : Outcome}

/-- The source alone fixes what a claim omits, assumes and leaves open. -/
theorem required {plan fs} (p : prepare g m = .ok (plan, fs)) (h : Claim g m scope ks pending out) :
    scope.omitted = omitted plan ∧ ks = slots fs ∧ pending = plan.pending := by
  obtain ⟨_, _, d, _⟩ := h
  cases p.symm.trans d.prepared
  exact ⟨d.omissions, d.slots, d.requests⟩

/-- Whether the source has this description: what is omitted, the constraints with their kinds in
source order, and the positions of the open refinements. The kernel evaluates it. -/
def described (g : Graph) (m : String) (scope : Scope) (ks : List Setting) (requests : List Nat) :
    Bool :=
  match prepare g m with
  | .error _ => false
  | .ok (plan, fs) => decide (scope.omitted = omitted plan) && decide (ks = slots fs) &&
      decide (requests = plan.pending.map (·.position))

/-- Under any other description there is no claim, for either outcome. -/
theorem undescribed (h : described g m scope ks (pending.map (·.position)) = false) :
    ¬ Claim g m scope ks pending out := by
  rintro ⟨plan, fs, d, _⟩
  simp [described, d.prepared, d.omissions, d.slots, d.requests] at h

/-- A model that gives no program has no claim, whatever is said about it. -/
theorem unread (h : (readC g m).toOption.isNone = true) : ¬ Claim g m scope ks pending out := by
  intro c
  obtain ⟨_, r, _⟩ := claim_slots c
  rw [r] at h
  cases h

theorem emptyTrace {f} : ¬ Claim g m scope ks pending (.violation [] f) := by
  rintro ⟨_, _, _, _, _, bad, _⟩
  exact bad

end SourceStatementV11.Refusals
