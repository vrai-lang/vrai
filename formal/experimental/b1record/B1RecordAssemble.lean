import B1RecordSweep

namespace B1.V1.Assembly
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {n m : Nat} {t : Table} {init flat : Bool} {q : Size} {r : Literal}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {ts : Fin cs.length → Machine.Term}

variable {fuel depth : Nat} {ws : Writes} {δ : Machine.Calls}

-- SourceSem.assemble's non-recursive step.
private def place (ctx : SourceSem.Ctx) (ws : Writes) (base : Option SourceSem.Val) (sp : Span)
    (d : FieldDecl) : SourceSem.Res SourceSem.Val :=
  match SourceSem.Ident.lookup d.name.text ws, base with
  | some v, _ => SourceSem.narrow ctx d.ty v
  | none, some (.record _ ns vs) =>
    match SourceSem.field d.name.text ns vs.toList with
    | some v => .ok v
    | none => .gap (.construct "spread" sp)
  | none, _ => .gap (.construct "missing field" sp)

-- Range membership is tested by the generated predicate, not on storage.
theorem store {k ty u v} (h : HasType k (SourceSem.ofType ctx ty)) (same : Same k u v) :
    SourceSem.narrow ctx ty u = .ok u := by
  unfold SourceSem.narrow
  generalize SourceSem.ofType ctx ty = vt at h ⊢
  cases h <;> cases same <;> rfl

private theorem restored {base d u sp}
    (absent : SourceSem.Ident.lookup d.name.text ws = none)
    (old : copy base d.name.text = some u) : place ctx ws base sp d = .ok u := by
  unfold place
  rw [absent]
  cases base with
  | none => contradiction
  | some v =>
    cases v <;> try contradiction
    unfold copy at old
    simp only [old]

private theorem extract {k u y} (h : Related k (.ok u) y) : ∃ v, Same k u v ∧ y = .ok v := by
  cases h with | ok same => exact ⟨_,same,rfl⟩

private theorem placed (schema : Schema cs ctx l) (found : Found fuel ctx s r.fs ws)
    (i : Fin cs.length)
    (run : Related (cs.get i).kind (readAt fuel ctx s r (cs.get i).key)
      ((ts i).evalIn depth δ ρ)) :
    ∃ pair : SourceSem.Val × TypedTLA.Val, Same (cs.get i).kind pair.1 pair.2 ∧
      place ctx ws (prior s r) r.span (cs.get i).decl = .ok pair.1 ∧
      (ts i).evalIn depth δ ρ = .ok pair.2 := by
  have lookup := found (cs.get i).key
  cases h : find r.fs (cs.get i).key with
  | some w =>
    rw [h] at lookup
    obtain ⟨u,hit,present⟩ := lookup
    simp only [readAt,h,hit] at run
    obtain ⟨v,same,eval⟩ := extract run
    refine ⟨(u,v),same,?_,eval⟩
    unfold place
    unfold Column.key at present
    rw [present]
    exact store (schema.typed _ (cs.get_mem i)).2 same
  | none =>
    rw [h] at lookup
    rw [readAt,h] at run
    cases old : copy (prior s r) (cs.get i).key <;> rw [old] at run
    · cases run
    · obtain ⟨v,same,eval⟩ := extract run
      exact ⟨(_,v),same,restored lookup old,eval⟩

private theorem collect {f : FieldDecl → SourceSem.Res SourceSem.Val} {σ : State cs}
    (all : ∀ i, f (cs.get i).decl = .ok (σ i).1) :
    SourceSem.mapM' f (cs.map Column.decl) = .ok (List.ofFn fun i => (σ i).1) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have head : f c.decl = .ok (σ 0).1 := all 0
    rw [List.map_cons,List.ofFn_succ,SourceSem.mapM',head,
      ih (σ := fun i => σ i.succ) (fun i => all i.succ)]
    rfl

theorem gathered (schema : Schema cs ctx l) (p : Plan cs ctx l env q r s ρ ts)
    (bound : 2*q.expanded ≤ fuel+1) (found : Found fuel ctx s r.fs ws) (depth δ) :
    ∃ σ : State cs, Receiver.Matches σ ∧
      assemble ctx s r ws = .ok (Receiver.record ctx.frame.state.name.text σ) ∧
      ∀ i, (ts i).evalIn depth δ ρ = .ok (σ i).2 := by
  have hs := fun i => placed (ts := ts) schema found i ((p.per i).runs fuel bound depth δ)
  let σ : State cs := fun i => Classical.choose (hs i)
  have facts := fun i => Classical.choose_spec (hs i)
  refine ⟨σ,fun i => (facts i).1,?_,fun i => (facts i).2.2⟩
  have done := collect (σ := σ) (f := place ctx ws (prior s r) r.span) (fun i => (facts i).2.1)
  simp only [assemble]
  rw [schema.source]
  have collected : SourceSem.assemble ctx (cs.map Column.decl) ws (prior s r) r.span =
      .ok (List.ofFn fun i => (σ i).1) := done
  rw [collected,List.map_map]
  rfl

end B1.V1.Assembly
