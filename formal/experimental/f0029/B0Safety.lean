import B0Retention

namespace F0029.B0
open Surface Pipeline.Surface
set_option Elab.async false

private theorem tup_injective {xs ys : List Bool} (same : xs.length = ys.length)
    (eq : tupV (xs.map TypedTLA.Val.bool) = tupV (ys.map TypedTLA.Val.bool)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at same
    | cons y ys =>
      simp only [List.length_cons,Nat.succ.injEq] at same
      cases xs <;> cases ys <;> simp [tupV] at same eq ⊢
      · exact eq
      · rename_i x xs y ys
        exact ⟨eq.1,List.cons.inj (ih (ys := y :: ys) (by simp [same]) eq.2)⟩

private theorem state_injective {σ τ : State n} (eq : List.ofFn σ = List.ofFn τ) : σ = τ := by
  funext i
  have h := congrArg (fun xs => xs[i.val]?) eq
  simpa [List.getElem?_eq_getElem,i.isLt] using h

theorem faithful (σ τ : State n) (eq : encode σ = encode τ) : σ = τ :=
  state_injective (tup_injective (by simp) eq)

private theorem named_injective {xs ys : List Bool}
    (eq : SourceSem.Vals.ofList (xs.map SourceSem.Val.bool) =
      SourceSem.Vals.ofList (ys.map SourceSem.Val.bool)) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [List.map_cons,SourceSem.Vals.ofList,SourceSem.Vals.cons.injEq,
        SourceSem.Val.bool.injEq] at eq
      rw [eq.1,ih eq.2]

theorem named (q : Reading) (σ τ : State q.program.fields.length)
    (eq : sourceEncode q σ = sourceEncode q τ) : σ = τ :=
  state_injective (named_injective (SourceSem.Val.record.inj eq).2.2)

/-- Orbit of the independently specified deterministic transition. -/
def tick (p : Program) : Nat → State p.fields.length
  | 0 => p.initial
  | i+1 => advance p (tick p i)

def Always (p : Program) : Prop :=
  ∀ i, ∀ b ∈ observations p (tick p i), b = true

variable {p : Program} {M : Pipeline.Model} {q : Reading} {g : Graph} {m : String}

theorem Agrees.reachable (h : Agrees p M) (v) :
    TypedTLA.Reachable M.Init M.Next v ↔ ∃ i, v = encode (tick p i) := by
  constructor
  · intro reach
    induction reach with
    | init first =>
      exact ⟨0,by simpa [Pipeline.Model.Init,h.1,tick] using first⟩
    | step _ move ih =>
      obtain ⟨i,rfl⟩ := ih
      rcases move with move | rfl
      · exact ⟨i+1,by simpa [Pipeline.Model.Next,(h.2 _).1,tick] using move⟩
      · exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    induction i with
    | zero => exact .init (by simp [Pipeline.Model.Init,h.1,tick])
    | succ i ih => exact .step ih (.inl (by simp [Pipeline.Model.Next,(h.2 _).1,tick]))

theorem Agrees.local_iff (h : Agrees p M) (σ) :
    M.Local (encode σ) ↔ ∀ b ∈ observations p σ, b = true := by
  have e : M.Holds (encode σ) ↔
      ∀ r ∈ M.invs.map (M.ev (Pipeline.Model.env (encode σ))), r = .ok (.bool true) := by
    simp [Pipeline.Model.Holds]
  rw [(h.2 σ).2] at e
  simp only [List.forall_mem_map,TypedTLA.EvalRes.ok.injEq,TypedTLA.Val.bool.injEq] at e
  simp [Pipeline.Model.Local,Pipeline.Model.NotDead,(h.2 σ).1,e]

theorem Agrees.safe (h : Agrees p M) (empty : M.assumes = []) :
    Pipeline.Safe M ↔ Always p := by
  have global : M.Global := by simp [Pipeline.Model.Global,Pipeline.Model.Init,empty,h.1]
  refine ⟨fun safe i => (h.local_iff _).mp (safe.2 _ ((h.reachable _).mpr ⟨i,rfl⟩)),?_⟩
  intro all
  refine ⟨global,?_⟩
  intro v reach
  obtain ⟨i,rfl⟩ := (h.reachable _).mp reach
  exact (h.local_iff _).mpr (all i)

private def verdicts (xs : List Bool) :=
  xs.map fun b => SourceSem.predOf (.ok (.bool b))

open SourceSem in
private theorem checks (xs : List Bool) (i : Nat) :
    (verdicts xs).find? isGap = none ∧
    firstIndex (· == .verdict .faults) i (verdicts xs) = none ∧
    (firstIndex (· == .verdict .fails) i (verdicts xs) = none ↔ ∀ b ∈ xs, b = true) := by
  induction xs generalizing i with
  | nil => exact ⟨rfl,rfl,by simp [firstIndex,verdicts]⟩
  | cons x xs ih =>
    obtain ⟨ng,nf,ok⟩ := ih (i+1)
    cases x
    · exact ⟨ng,nf,by simp [verdicts,firstIndex,predOf]⟩
    · exact ⟨ng,nf,by rw [List.forall_mem_cons,and_iff_right rfl]; exact ok⟩

open SourceSem in
theorem diagnose_iff {ctx : Ctx} {v w : Val} {xs : List Bool}
    (run : step ctx v = .done [w] false) (pred : preds ctx v = verdicts xs) :
    diagnose ctx v = .ok none ↔ ∀ b ∈ xs, b = true := by
  obtain ⟨ng,nf,ok⟩ := checks xs 0
  rw [← ok]
  simp only [diagnose,run,pred,ng,nf,Bool.false_eq_true,↓reduceIte]
  cases firstIndex (· == .verdict .fails) 0 (verdicts xs) <;> simp

open SourceSem in
theorem source_reachable {ctx : Ctx}
    (run : ∀ σ, step ctx (sourceEncode q σ) = .done [sourceEncode q (advance q.program σ)] false)
    (v : Val) : Reachable ctx [sourceEncode q q.program.initial] v ↔
      ∃ i, v = sourceEncode q (tick q.program i) := by
  constructor
  · intro reach
    induction reach with
    | start first => exact ⟨0,List.mem_singleton.mp first⟩
    | step _ move ih =>
      obtain ⟨i,rfl⟩ := ih
      exact ⟨i+1,by simpa [Follows,successors,run,dedup,tick] using move⟩
  · rintro ⟨i,rfl⟩
    induction i with
    | zero => exact .start (.head _)
    | succ i ih => exact .step ih (by simp [Follows,successors,run,dedup,tick])

theorem SourceAgrees.safe (h : SourceAgrees g m q) :
    SourceSem.Safe g m ↔ Always q.program := by
  obtain ⟨ctx,load,_,_,_,_,run⟩ := h
  have reach := source_reachable (q := q) (ctx := ctx) (fun σ => (run σ).1)
  have local_ (σ) := diagnose_iff (xs := observations q.program σ) (run σ).1 (run σ).2
  rw [SourceSem.Safe,load]
  constructor
  · exact fun safe i => (local_ _).mp (safe _ ((reach _).mpr ⟨i,rfl⟩))
  · intro all v mem
    obtain ⟨i,rfl⟩ := (reach v).mp mem
    exact (local_ _).mpr (all i)

theorem independent_preservation {a : Payload g m} (h : OriginAgreement q a.checked.source)
    (clean : NoExtras a.full) (source : SourceAgrees g m q)
    (core : Agrees q.program a.checked.model) (prod : Agrees q.program a.full.model.M) :
    Preserves q a := by
  have empty : a.checked.model.assumes = [] := by
    have eq := congrArg List.length a.checked.assumptions
    simpa [Machine.Source.assumptions,h.closed] using eq
  unfold NoExtras at clean
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,plain,assumes,_⟩ := clean
  exact ⟨faithful,named q,source,core,prod,
    (core.safe empty).trans source.safe.symm,
    (Pipeline.safeC_iff_safe plain).trans ((prod.safe assumes).trans source.safe.symm)⟩

run_cmd Induction.audit ``independent_preservation
#print axioms independent_preservation

end F0029.B0
