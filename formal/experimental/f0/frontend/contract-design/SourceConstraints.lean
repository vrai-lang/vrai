import ConstraintSafe
import SourceFamily
import CanonicalAgreement

/-! Unsigned source v1.1 design. The v1.0 claim refuses every nonempty
constraint slot (`refuse_constraints`). This one fills that slot with the
constraints the reader derives from the bound source. No driver imports it. -/

namespace SourceDraft
open SourceSem F0.Constrained

/-- `Claim` with the reserved slot in use. Every premise of the v1.0 claim
stays. The only entries that may leave a Full view are the constraints, and
each of those is named in the claim and checked by `SafeC`. -/
def ClaimC (g : Surface.Graph) (m : String) (scope : Scope) (constraints : List Setting)
    (pending : List F0.Loading.Pending) (out : Outcome) : Prop :=
  ∃ c, F0.Constrained.read g m = .ok c ∧ c.base.plan.source = g ∧
    scope.omitted = omitted c.base.plan ∧ pending = c.base.plan.pending ∧
    constraints = c.filters.map (·.setting) ∧
    (scope = .Full → c.base.coverage = .full ∧ c.base.plan.view.graph =
      (if c.filters.isEmpty then c.base.plan.canonical else strip c.base.plan.canonical m) ∧
      pending = []) ∧
    c.base.starts ≠ [] ∧ checkAssumptions c.base.ctx c.base.ctx.frame.assumptions = none ∧
    match out with
    | .safe => c.SafeC
    | .violation tr f => c.ViolationC tr f

/-- An empty slot is exactly the v1.0 claim. -/
theorem claim_plain {g m scope pending out} :
    ClaimC g m scope [] pending out ↔ Claim g m scope [] pending out := by
  constructor
  · rintro ⟨⟨c,ks⟩,r,src,om,pend,cs,full,ne,as,verdict⟩
    have : ks = [] := List.map_eq_nil_iff.mp cs.symm
    subst this
    refine ⟨c,read_plain.mp r,src,om,pend,rfl,full,ne,as,?_⟩
    cases out <;> exact verdict
  · rintro ⟨c,r,src,om,pend,_,full,ne,as,verdict⟩
    refine ⟨⟨c,[]⟩,read_plain.mpr r,src,om,pend,rfl,full,ne,as,?_⟩
    cases out <;> exact verdict

/-- The slot cannot be dropped or altered. It is a function of the source. -/
theorem claim_constraints {g m scope scope' ks ks' pending pending' out out'}
    (a : ClaimC g m scope ks pending out) (b : ClaimC g m scope' ks' pending' out') :
    ks = ks' ∧ scope.omitted = scope'.omitted := by
  obtain ⟨c,rc,_,oc,_,kc,_⟩ := a
  obtain ⟨d,rd,_,od,_,kd,_⟩ := b
  cases rc.symm.trans rd
  exact ⟨kc.trans kd.symm, oc.trans od.symm⟩

theorem recover_fullC {g m scope ks pending} (h : ClaimC g m scope ks pending .safe)
    (empty : scope.omitted = []) : pending = [] ∧ F0.Constrained.SafeC g m .full := by
  obtain ⟨c,r,_,_,_,_,full,_,_,safe⟩ := h
  obtain ⟨coverage,_,none⟩ := full ((full_iff _).mp empty)
  exact ⟨none,c,⟨r,coverage⟩,safe⟩

def resultC (g : Surface.Graph) (m : String) (coverage : F0.Canonical.Coverage) : Outcome → Prop
  | .safe => F0.Constrained.SafeC g m coverage
  | .violation tr f => F0.Constrained.ViolationC g m coverage tr f

theorem fromConstrained {g m scope pending constraints c coverage out}
    (bound : F0.Constrained.Bound g m coverage c)
    (source : c.base.plan.source = g)
    (metadata : Scope.omitted scope = omitted c.base.plan)
    (requests : pending = c.base.plan.pending)
    (filters : constraints = c.filters.map (·.setting))
    (full : scope = .Full → c.base.coverage = .full ∧ c.base.plan.view.graph =
      (if c.filters.isEmpty then c.base.plan.canonical else strip c.base.plan.canonical m) ∧
      pending = [])
    (nonempty : c.base.starts ≠ [])
    (assumptions : checkAssumptions c.base.ctx c.base.ctx.frame.assumptions = none)
    (proof : resultC g m coverage out) : ClaimC g m scope constraints pending out := by
  refine ⟨c,bound.1,source,metadata,requests,filters,full,nonempty,assumptions,?_⟩
  cases out with
  | safe =>
    obtain ⟨d,hd,p⟩ := proof
    cases hd.1.symm.trans bound.1
    exact p
  | violation tr f =>
    obtain ⟨d,hd,p⟩ := proof
    cases hd.1.symm.trans bound.1
    exact p

/-! ### The reserved `SafeC`

`SourceStatement` states `SafeC` over the frozen step and predicates. Where
those answer at every raw reachable state, both definitions agree. -/

private theorem firstIndex_none {p : Pred → Bool} : ∀ {i ps}, firstIndex p i ps = none →
    ∀ x ∈ ps, p x = false
  | _, [], _ => by simp
  | i, x::xs, h => by
    unfold firstIndex at h
    split at h
    · cases h
    · rename_i hx
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simpa using hx
      · exact firstIndex_none h y hy

private theorem firstIndex_all {p : Pred → Bool} : ∀ {i ps}, (∀ x ∈ ps, p x = false) →
    firstIndex p i ps = none
  | _, [], _ => rfl
  | i, x::xs, h => by
    unfold firstIndex
    rw [h x (by simp)]
    exact firstIndex_all fun y hy => h y (List.mem_cons_of_mem _ hy)

private theorem priority_holds {c : Ctx} {v ps} :
    ExpandedSystem.priority c (.done [v] false) ps = .ok none ↔ ∀ p ∈ ps, p = .verdict .holds := by
  constructor
  · intro h p hp
    unfold ExpandedSystem.priority at h
    dsimp only at h
    split at h
    · cases h
    rename_i gap
    simp only [Bool.false_eq_true, ite_false] at h
    split at h
    · cases h
    rename_i faults
    split at h
    · cases h
    rename_i fails
    have nf := firstIndex_none faults p hp
    have nx := firstIndex_none fails p hp
    cases p with
    | gap g =>
      exfalso
      cases e : ps.find? isGap with
      | none => exact absurd rfl (List.find?_eq_none.mp e _ hp)
      | some q => cases q with
        | gap g => exact gap g e
        | verdict => exact absurd (List.find?_some e) (by simp [isGap])
    | verdict x => cases x <;> simp_all
  · intro h
    have none : ps.find? isGap = none := by
      rw [List.find?_eq_none]
      intro p hp
      rw [h p hp]
      simp [isGap]
    unfold ExpandedSystem.priority
    simp only [none]
    rw [firstIndex_all (fun p hp => by rw [h p hp]; rfl),
      firstIndex_all (fun p hp => by rw [h p hp]; rfl)]
    simp

private theorem invariants_frozen {c : Base} {v f} (h : diagnose c.ctx v = .ok f) :
    invariants c v = .ok none ↔ ∀ p ∈ preds c.ctx v, p = .verdict .holds := by
  have answered : ∀ g, ExpandedSystem.priority c.ctx (.done [v] false) (preds c.ctx v) ≠ .gap g := by
    intro g e
    unfold ExpandedSystem.priority at e
    dsimp only at e
    split at e
    · rename_i g' found
      unfold diagnose at h
      simp only [found] at h
      split at h <;> cases h
    · simp only [Bool.false_eq_true, ite_false] at e
      repeat' first | contradiction | split at e
  rw [← priority_holds (c := c.ctx) (v := v)]
  unfold invariants
  dsimp only
  split
  · rename_i e
    exact absurd e (answered _)
  · rename_i e
    exact absurd e (answered _)
  · rfl

theorem reserved {c : F0.Constrained.Context} (known : F0.Canonical.Supported c.base) :
    c.SafeC ↔ SafeC c.base.ctx c.base.starts c.filters := by
  have diag : ∀ v, Reachable c.base.ctx c.base.starts v →
      diagnostic c.base v = diagnose c.base.ctx v ∧
      F0.Constrained.edges c.base v = successors c.base.ctx v := by
    intro v h
    obtain ⟨f,e⟩ := known v h
    have k := F0.Canonical.completed (c := c.base) e
    exact ⟨(diagnostic_canonical k).trans e.symm,
      (edges_canonical k).trans (F0.Canonical.edges_completed e)⟩
  have side : ∀ v r, Reachable c.base.ctx c.base.starts v →
      (Boundary c.base v r ↔ boundary c.base.ctx v r) := by
    intro v r h
    obtain ⟨f,e⟩ := known v h
    unfold Boundary boundary
    rw [invariants_frozen e]
  have reach : ∀ v, Within c.base c.filters v → Reachable c.base.ctx c.base.starts v := by
    intro v h
    induction h with
    | start h => exact .start h
    | step _ e _ ih => exact .step ih (by rw [(diag _ ih).2] at e; exact e)
  have same : ∀ v, Within c.base c.filters v ↔ InModel c.base.ctx c.base.starts c.filters v := by
    intro v
    constructor
    · intro h
      induction h with
      | start h ok => exact .start h ok
      | step u e ok ih => exact .step ih (by rw [(diag _ (reach _ u)).2] at e; exact e) ok
    · intro h
      induction h with
      | start h ok => exact .start h ok
      | step _ e ok ih => exact .step ih (by rw [(diag _ (reach _ ih)).2]; exact e) ok
  unfold F0.Constrained.Context.SafeC SafeC
  split
  · rename_i e
    simp only [e]
    exact F0.Canonical.agreeSafe known
  · rename_i k ks e
    simp only [e]
    rw [← e]
    unfold Filtered
    refine and_congr Iff.rfl (and_congr ?_ ?_)
    · exact forall_congr' fun v => forall_congr' fun h => side v _ (.start h)
    · refine forall_congr' fun v => ?_
      rw [same v]
      refine forall_congr' fun h => ?_
      have r := reach v ((same v).mpr h)
      rw [(diag v r).1, (diag v r).2]
      refine and_congr Iff.rfl (forall_congr' fun w => ?_)
      exact forall_congr' fun hw => side w _ (.step r hw)

end SourceDraft
