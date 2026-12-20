import B0Local

namespace F0029.B0
open Surface Machine
open TypedTLA (ValEnv EvalRes)
set_option Elab.async false

variable {n k : Nat} {ρ : ValEnv} {a : Machine.Term}

theorem select_eval (σ : State n) (i : Fin n) (h : a.eval k ρ = .ok (encode σ)) :
    (selectColumn a n i.val).eval k ρ = .ok (.bool (σ i)) := by
  induction n generalizing a with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      have eq : i = 0 := Fin.ext (by omega)
      subst i
      rw [encode,List.ofFn_succ] at h
      exact h
    | succ n =>
      rw [encode_pair] at h
      refine Fin.cases ?_ (fun j => ?_) i
      · change (Machine.Term.left a).eval k ρ = _
        unfold Machine.Term.eval at *
        rw [Machine.Term.evalIn,h]
      · apply ih (fun z => σ z.succ) j (a := .right a)
        unfold Machine.Term.eval at *
        rw [Machine.Term.evalIn,h]

theorem Represents.evaluates {x : Term n} (h : Represents x a) (σ : State n) (k : Nat) :
    a.eval k (Machine.Source.bind (encode σ)) = .ok (.bool (eval σ x)) := by
  induction h with
  | lit => rfl
  | read i => exact select_eval σ i rfl
  | neg _ ih =>
    unfold Machine.Term.eval at *
    rw [Machine.Term.evalIn,ih,eval]
  | @conj x _ y _ _ _ l r =>
    unfold Machine.Term.eval at *
    rw [Machine.Term.evalIn,l,eval]
    cases eval σ x <;> simp [r]

theorem packed_eval {ts : Fin n → Machine.Term} (σ : State n)
    (packed : pack Machine.Term.join (List.ofFn ts) = some a)
    (values : ∀ i, (ts i).eval k ρ = .ok (.bool (σ i))) :
    a.eval k ρ = .ok (encode σ) := by
  induction n generalizing a with
  | zero => simp [pack] at packed
  | succ n ih =>
    cases n with
    | zero =>
      simp [List.ofFn_succ,pack] at packed
      subst a
      rw [encode,List.ofFn_succ]
      exact values 0
    | succ j =>
      rw [List.ofFn_succ,List.ofFn_succ,pack] at packed
      obtain ⟨t,ht,eq⟩ := Option.bind_eq_some_iff.mp packed
      have step : pack Machine.Term.join (List.ofFn fun i : Fin (j+1) => ts i.succ) = some t := by
        rw [List.ofFn_succ]; exact ht
      cases Option.some.inj eq
      have tail := ih (fun i => σ i.succ) step (fun i => values i.succ)
      unfold Machine.Term.eval at *
      rw [Machine.Term.evalIn,values 0,tail,encode_pair]

theorem Packed.start {bs : State n} (p : Packed (fun i => .lit (bs i)) a) (k : Nat) :
    a.eval k (fun _ => none) = .ok (encode bs) := by
  obtain ⟨ts,pack,rel⟩ := p
  apply packed_eval bs pack
  intro i
  have h := rel i
  generalize ts i = t at h ⊢
  cases h
  rfl

theorem Packed.step {xs : Fin n → Term n} (p : Packed xs a) (σ : State n) (k : Nat) :
    a.eval k (Machine.Source.bind (encode σ)) = .ok (encode (fun i => eval σ (xs i))) := by
  obtain ⟨ts,pack,rel⟩ := p
  exact packed_eval _ pack fun i => (rel i).evaluates σ k

theorem ordered_eval {ps : List (Predicate n)} {qs : List (Request ps.length)} {ts}
    (h : Across (Requested ps) qs ts) (σ : State n) (k : Nat) :
    ts.map (fun t => t.eval k (Machine.Source.bind (encode σ))) =
      (qs.map fun o => eval σ (ps.get o.target).body).map fun b => EvalRes.ok (.bool b) := by
  induction h with
  | nil => rfl
  | cons head _ ih =>
    unfold Requested at head
    rw [List.map_cons,List.map_cons,List.map_cons,head.evaluates,ih]

variable {g : Graph} {m : String} {q : Reading} {c : Checked g m}

theorem OriginAgreement.initial (h : OriginAgreement q c.source) :
    c.model.evA (fun _ => none) c.model.init = ([encode q.program.initial],false) := by
  obtain ⟨_,a,_,eq,init,_⟩ := h.resolved
  rw [c.initial,Machine.Source.initial,Machine.Source.entry,eq]
  change (Step.give a).run _ _ = _
  rw [Step.run,init.start]

theorem core_ready (spec : SpecB0 g m q) (bound : Within language q) :
    ∃ c : Checked g m, produce g m = some c ∧ Finite.ready c = true ∧
      c.model.evA (fun _ => none) c.model.init = ([encode q.program.initial],false) := by
  obtain ⟨c,ok,h,_⟩ := produce_complete_of_source spec bound
  exact ⟨c,ok,h.ready h.initial,h.initial⟩

theorem core_evaluation : CoreEvaluation := by
  intro g m q c _ _ h requests
  refine ⟨h.initial,fun σ => ⟨?_,?_⟩⟩
  · obtain ⟨_,_,b,eq,_,step,_⟩ := h.resolved
    rw [c.successors,Machine.Source.successors,eq]
    change (Step.give b).run _ _ = _
    rw [Step.run,step.step]
    rfl
  · rw [c.observations,Machine.Source.observations,Machine.Source.checks,h.generated]
    exact ordered_eval requests.ordered σ _

/-- Executable success already follows before relating the separate source interpreter. -/
theorem elaborate_success (plain : Plain g m) (spec : SpecB0 g m q)
    (bound : Within language q) :
    ∃ a, elaborate g m = .ok a ∧ Finite.ready a.checked = true ∧
      RetainsExactly q a ∧ Agrees q.program a.full.model.M := by
  obtain ⟨a,prod,recOK,_,tr,_,_,same,keep,ev⟩ := production plain spec bound
  obtain ⟨c,ok,ready,_⟩ := core_ready spec bound
  cases Option.some.inj (ok.symm.trans prod)
  obtain ⟨_,ordinary⟩ := plain
  refine ⟨a,?_,ready,keep,ev⟩
  rw [elaborate,classify_ok.mpr ⟨spec,bound⟩]
  simp only [compile,ordinary,prod,ready,recOK,tr,← same]
  rfl

run_cmd Induction.audit ``elaborate_success
#print axioms elaborate_success
run_cmd Induction.audit ``core_ready
run_cmd Induction.audit ``core_evaluation
#print axioms core_ready
#print axioms core_evaluation

end F0029.B0
