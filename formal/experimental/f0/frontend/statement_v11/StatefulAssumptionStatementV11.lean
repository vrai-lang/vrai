import EmptyInitStatementV11
import AssumeStatementV11
import V11Refuse

/-!
# A failed precondition of a stateful model (experimental, unsigned)

The original graph includes the imports. The assumptions run after linking
and constant checks, before initialization. No assertion about the result
of running the initializer, a state, or an expectation follows.
-/
namespace StatefulAssumptionStatementV11
open Surface F0.V11
open EmptyInitStatementV11 (Start atInit)
open F0.Loading (Plan)

/-- Take the setting from the composed model, before any projection. Resolve
its names in the environment used by the state loader, including constants. -/
def setting (g : Graph) (m : String) : Option (Nat × List String × Env) := do
  let .ok (_, _, _, es) := canonical g m | none
  let some (pos, _, _) := SourceSem.settingAt es "assumptions" | none
  let .ok xs := listAt es "assumptions" | none
  let .ok names := namesOf xs | none
  let .ok (plan, []) := prepare g m | none
  let .ok (_, all) := SourceSem.entryItems plan.view.graph | none
  let items := all.filter (!isTest ·)
  let .ok model := SourceSem.selectModel m items | none
  let .ok (_, env) := environment items (entriesOf model) | none
  return (pos, names, env)

def roots (s : Start) : List Entry :=
  [(true, s.init), (true, s.base.next)] ++
    (s.predicates ++ s.base.invariants ++ s.base.terminal.toList).map (false, ·)

/-- Check the entire table, including the compiled bodies. With no pending
maps or constraints these are exactly the roots of the state loader. -/
def recover (g : Graph) (m : String) (s : Start) : Option (List Assumption × Prog) :=
  match setting g m with
  | none => none
  | some (pos, names, env) =>
    match bindFrom env pos 0 names with
    | .error _ => none
    | .ok as =>
      match defsOf env with
      | .error _ => none
      | .ok defs =>
        match linkModel env (roots s) with
        | .error _ => none
        | .ok p => some (as, { p with defs })

def context (s : Start) (as : List Assumption) : AssumeContext := ⟨s.base.prog, as, none⟩

structure Describes (g : Graph) (m : String) (as : List Assumption) (s : Start) : Prop where
  prepared : ∃ p : Plan, prepare g m = .ok (p, []) ∧ p.source = g ∧
    p.pending = [] ∧ p.view.metadata.excluded = []
  linked : ∀ (α : Type) (k : Start → Load α), atInit g m k = k s
  resolved : recover g m s = some (as, s.base.prog)
  ordered : as.map (·.pred) = s.predicates

def Claim (g : Graph) (m : String) (as : List Assumption) (i : Nat) : Prop :=
  ∃ s, Describes g m as s ∧ (context s as).Gives (.assumptionFalse i) ∧
    readC g m = .error (.stop (.assumptionFalse i))

/-- The same continuation that loadWith uses stops before generating candidates. -/
theorem stopped {g m as i s} (d : Describes g m as s)
    (h : (context s as).Gives (.assumptionFalse i)) :
    ∀ p, prepare g m = .ok (p, []) → loadWith p m [] = .stop (.assumptionFalse i) := by
  intro p prep
  have reached := d.linked _ EmptyInitStatementV11.finish
  simp only [atInit, prep, EmptyInitStatementV11.requests, List.map_nil] at reached
  have fail : assumptions s.base.prog 0 (as.map (·.pred)) = .stop (.assumptionFalse i) :=
    AssumeContext.gives_loader h
  rw [d.ordered] at fail
  rw [EmptyInitStatementV11.loader, reached]
  simp only [EmptyInitStatementV11.finish, fail] <;> rfl

def inScope (g : Graph) (m : String) : Bool :=
  match prepare g m with
  | .error _ => false
  | .ok (p, fs) => fs.isEmpty && p.pending.isEmpty && p.view.metadata.excluded.isEmpty

/-- The kernel computes the preparation, the linked program under an
arbitrary continuation, and the bounded evaluation. A gap is no result. -/
theorem certify {g : Graph} {m : String} {as : List Assumption} {i : Nat} (s : Start) (scope : inScope g m = true)
    (linked : ∀ (α : Type) (k : Start → Load α), atInit g m k = k s)
    (resolved : recover g m s = some (as, s.base.prog))
    (ordered : as.map (·.pred) = s.predicates)
    (evaluated : (context s as).judge = .ok (.assumptionFalse i))
    (identity : (!((g.files.map (·.path)).contains g.entry && distinct (g.files.map (·.path)) &&
      g.models.contains m && distinct g.models)) = false) :
    Claim g m as i := by
  unfold inScope at scope
  split at scope
  · cases scope
  rename_i p fs prep
  simp only [Bool.and_eq_true, List.isEmpty_iff] at scope
  obtain ⟨⟨rfl, pending⟩, excluded⟩ := scope
  have d : Describes g m as s :=
    ⟨⟨p, prep, prepare_source prep, pending, excluded⟩, linked, resolved, ordered⟩
  have h := AssumeContext.judge_sound evaluated
  refine ⟨s, d, h, ?_⟩
  unfold readC
  dsimp only
  rw [identity, prep]
  simp [stopped d h p prep]

/-- Even repeated names have fixed occurrences and function indices.
The linked program itself is unique, so the bodies at those indices are fixed. -/
theorem claim_fixed {g m as bs i j} (a : Claim g m as i) (b : Claim g m bs j) :
    as = bs ∧ i = j ∧ ∀ s t, Describes g m as s → Describes g m bs t → s = t := by
  have unique : ∀ s t, Describes g m as s → Describes g m bs t → s = t := by
    intro s t d e
    exact Load.ok.inj ((d.linked _ Load.ok).symm.trans (e.linked _ Load.ok))
  obtain ⟨s, d, _, ha⟩ := a
  obtain ⟨t, e, _, hb⟩ := b
  cases unique s t d e
  have same := Option.some.inj (d.resolved.symm.trans e.resolved)
  cases ha.symm.trans hb
  exact ⟨congrArg Prod.fst same, rfl, unique⟩

theorem claim_source {g m as i} (h : Claim g m as i) :
    ∃ s pos names env, Describes g m as s ∧ setting g m = some (pos, names, env) ∧
      as.map (·.name) = names ∧
      as.map (·.at_) = (List.range names.length).map (⟨pos, ·⟩) ∧
      ∀ a ∈ as, functionNamed env "" a.name = .ok a.pred ∧
        ∃ f b, nth env.funcs a.pred = some f ∧ compileFn env f = .ok b ∧
          nth s.base.prog.funcs a.pred = some b := by
  obtain ⟨s, d, _⟩ := h
  have r := d.resolved
  unfold recover at r
  split at r <;> try contradiction
  rename_i pos names env found
  split at r <;> try contradiction
  rename_i xs bound
  split at r <;> try contradiction
  rename_i defs _
  split at r <;> try contradiction
  rename_i p linked
  have eq := Option.some.inj r
  have same : xs = as := congrArg Prod.fst eq
  subst xs
  obtain ⟨ns, ps, all⟩ := bindFrom_ok bound
  refine ⟨s, pos, names, env, d, found, ns, by rw [ps, List.range_eq_range'], fun a ha => ⟨all a ha, ?_⟩⟩
  have body := link_body (i := a.pred) (linkModel_link linked) (by
    have mem : a.pred ∈ s.predicates := by rw [← d.ordered]; exact List.mem_map_of_mem ha
    exact List.mem_append_right _ (List.mem_map.mpr
      ⟨a.pred, by simp [mem], rfl⟩))
  have prog : ({ p with defs } : Prog) = s.base.prog := congrArg Prod.snd eq
  rw [← prog]
  exact body

theorem claim_first {g m as i} (h : Claim g m as i) :
    ∃ s, Describes g m as s ∧ (context s as).BeforeU i ∧ (context s as).AtU i .fails := by
  obtain ⟨s, d, gives, _⟩ := h
  have meant : (context s as).GivesU (.assumptionFalse i) :=
    GivesBy.mono (fun _ _ => AssumeContext.answer_meant) gives
  exact ⟨s, d, meant⟩

theorem claim_some {g m as i} (h : Claim g m as i) : as ≠ [] := by
  obtain ⟨_, _, _, a, here, _⟩ := claim_first h
  intro empty
  change as[i]? = some a at here
  simp [empty] at here

theorem claim_no_states {g m as i} (h : Claim g m as i) :
    (∀ scope ks pending o, ¬ SourceStatementV11.Claim g m scope ks pending o) ∧
    (∀ scope ks ps pending o, ¬ StepStatementV11.Claim g m scope ks ps pending o) ∧
    ∀ route scope ks ps rs pending o, ¬ RefineStatementV11.Claim g m route scope ks ps rs pending o := by
  obtain ⟨_, _, _, read⟩ := h
  have silent : Silent g m := silent_of_unread (by rw [read]; rfl)
  have none : ∀ c, readC g m ≠ .ok c := by intro c; rw [read]; simp
  have noStep : ∀ scope s, ¬ BoundS g m scope s :=
    fun _ _ b => none _ (boundC_of_boundS b).1
  refine ⟨?_, ?_, ?_⟩
  · rintro scope ks pending o ⟨_, _, _, v⟩
    cases o with
    | safe => exact (silent _).1 v
    | violation => exact (silent _).2 _ _ v
  · rintro scope ks ps pending o ⟨_, _, _, v⟩
    cases o with
    | safe => obtain ⟨_, b, _⟩ := v; exact noStep _ _ b
    | violation => exact (silent _).2 _ _ v
    | stepViolation => obtain ⟨_, b, _⟩ := v; exact noStep _ _ b
  · rintro route scope ks ps rs pending o ⟨_, _, _, v⟩
    cases o with
    | safe => obtain ⟨_, b, _⟩ := v; exact noStep _ _ (boundS_of_boundR b)
    | violation => exact (silent _).2 _ _ v
    | stepViolation => obtain ⟨_, b, _⟩ := v; exact noStep _ _ b
    | refinementViolation => obtain ⟨_, b, _⟩ := v; exact noStep _ _ (boundS_of_boundR b)

end StatefulAssumptionStatementV11
