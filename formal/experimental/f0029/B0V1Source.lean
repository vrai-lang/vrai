import B0V1Statement
import B0V1Translation

namespace F0029.B0.V1
open Surface SourceSem
set_option Elab.async false

variable {g : Graph} {call : Scope.Invocation} {q : Reading}
  {requests : List RequestSite} {result : Summary} {s : Scope.Receipt Val}

instance (entry q requests b) : Decidable (Layout entry q requests b) := by
  unfold Layout
  infer_instance

/-- Check the public result against the particular rows that the source
    checker consumes. Keep both indices even though B0 generates no slots. -/
def Matches (requests : List RequestSite) (b : Scope.Binding) :
    Summary → Scope.Claim Val → Prop
  | .closure n, .closure rows => rows.length = n ∧ rows ≠ []
  | .invariant name i slot n, .failure (.predicateFalse j) (.invariant occ) rows =>
    rows.length = n ∧ i = slot ∧ slot = j ∧ occ.index = i ∧
    requests[i]?.map RequestSite.name = some name ∧ b.invariants[i]? = some occ
  | _, _ => False

instance (rs b r c) : Decidable (Matches rs b r c) := by
  unfold Matches
  split <;> infer_instance

def sourceOK (g : Graph) (call : Scope.Invocation) (q : Reading)
    (requests : List RequestSite) (result : Summary) (s : Scope.Receipt Val) : Bool :=
  decide (Layout g.entry q requests s.binding ∧ s.binding.mode = .engineLinked ∧
    Matches requests s.binding result s.claim) &&
  s.accepts limits g call (Outcome.evidence g call.model s.binding)

private theorem path_failure {ctx starts f v vs}
    (path : SourceSem.Path ctx f v vs) (reach : Reachable ctx starts v) :
    ∃ w, Reachable ctx starts w ∧ diagnose ctx w = .ok (some f) := by
  induction vs generalizing v with
  | nil => exact ⟨v,reach,path⟩
  | cons w ws ih => exact ih path.2.2 (.step reach path.2.1)

theorem unsafe_of_replay {m tr f} (replay : Replay g m tr f) : ¬ Safe g m := by
  intro safe
  unfold Replay at replay
  split at replay
  · rename_i ctx starts v vs h
    obtain ⟨w,reach,bad⟩ := path_failure replay.2 (.start replay.1)
    unfold Safe at safe
    rw [h] at safe
    rw [safe w reach] at bad
    cases bad
  · contradiction

theorem certify {c : Machine.Checked g call.model}
    (derived : Derived q c) (ok : sourceOK g call q requests result s = true) :
    Certifies contract g call requests result s := by
  unfold sourceOK at ok
  obtain ⟨checks,accepted⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sites,engine,matched⟩ := of_decide_eq_true checks
  obtain ⟨bound,checked,_⟩ := Scope.accepts_sound accepted
  obtain ⟨_,plain⟩ := derived.accepted
  have sound := Outcome.receipt_sound plain accepted
  refine ⟨rfl,derived.accepted,⟨q,derived.spec,derived.bounded,sites⟩,bound,engine,accepted,?_⟩
  generalize hc : s.claim = claim at matched checked ⊢
  unfold Matches at matched
  split at matched
  · rename_i n rows
    obtain ⟨len,nonempty⟩ := matched
    refine ⟨len,nonempty,?_,(sound.1 _ hc).1⟩
    have closed : checkSafe g call.model rows = true := (Bool.and_eq_true_iff.mp checked).2
    unfold checkSafe at closed
    split at closed
    · exact ⟨_,_,by assumption,closedSafe_closure closed⟩
    · contradiction
  · rename_i name i slot n j occ rows
    obtain ⟨len,phys,rfl,idx,key,atIndex⟩ := matched
    obtain ⟨bad,_,read⟩ := sound.2 _ _ _ hc
    exact ⟨len,phys,rfl,idx,key,atIndex,read,bad,
      Outcome.receipt_reported accepted _ _ _ hc,unsafe_of_replay bad.replay⟩
  · contradiction

/-- A fixed receipt determines the contract, request list and result.
    This includes both failure indices and the ordered trace length. -/
theorem Certifies.unique {tag tag' requests' result'}
    (h : Certifies tag g call requests result s)
    (h' : Certifies tag' g call requests' result' s) :
    tag = tag' ∧ requests = requests' ∧ result = result' := by
  obtain ⟨q,hq,_,sites⟩ := h.selected
  obtain ⟨q',hq',_,sites'⟩ := h'.selected
  cases reading_unique hq hq'
  have eq := sites.1.trans sites'.1.symm
  subst requests'
  refine ⟨h.version.trans h'.version.symm,rfl,?_⟩
  have l := h.verdict
  have r := h'.verdict
  generalize s.claim = claim at l r
  unfold Verdict at l
  split at l
  · cases result' with
    | closure => exact congrArg Summary.closure (l.1.symm.trans r.1)
    | invariant => cases r
  · cases result' with
    | closure => cases r
    | invariant =>
      simp only [Verdict] at r
      obtain ⟨rfl,rfl,rfl,_,key,_⟩ := l
      obtain ⟨rfl,rfl,rfl,_,key',_⟩ := r
      cases Option.some.inj (key.symm.trans key')
      rfl
  · contradiction

run_cmd Induction.audit ``Certifies.unique
#print axioms Certifies.unique
run_cmd Induction.audit ``certify
#print axioms certify
end F0029.B0.V1
