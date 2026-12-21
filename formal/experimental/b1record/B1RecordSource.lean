import B1RecordPack

namespace B1.V1.Assembly
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {n m : Nat} {t : Table} {init flat : Bool} {q : Size} {r : Literal}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {ts : Fin cs.length → Machine.Term}

abbrev Writes := List (String × SourceSem.Val)

def written (fuel : Nat) (ctx : SourceSem.Ctx) (s : SourceSem.Env) (w : Write) :
    SourceSem.Res (String × SourceSem.Val) := do
  let (x,e) := w
  match e with
  | some e => pure (x.text, ← SourceSem.eval fuel ctx s e)
  | none => pure (x.text, ← SourceSem.resolveName ctx s x.text)

def assemble (ctx : SourceSem.Ctx) (s : SourceSem.Env) (r : Literal) (ws : Writes) :
    SourceSem.Res SourceSem.Val := do
  let st := ctx.frame.state
  let vs ← SourceSem.assemble ctx st.fields ws (prior s r) r.span
  return .record st.name.text (st.fields.map (·.name.text)) (.ofList vs)

private theorem noExtra {ks ds : List String} (h : ks ⊆ ds) :
    ks.any (· ∉ ds) = false := by
  apply List.any_eq_false.mpr
  intro k m
  simp [h m]

private theorem supported (a : Layout cs ctx l env) (ok : Syntax n env init t m flat q r) :
    SourceSem.recordIssue ctx.frame.state ⟨[r.id],r.path⟩ r.fs r.spread = none := by
  have named := ok.owner
  rw [a.owner,a.schema.owner,Bool.or_comm] at named
  have part := partition a ok
  have declared : ctx.frame.state.fields.map (·.name.text) = cs.map Column.key := by
    rw [a.schema.source,List.map_map]; rfl
  have absent : r.spread.isNone = true →
      (cs.map Column.key).any (· ∉ r.fs.map key) = false :=
    fun h => noExtra (part.complete (Option.isNone_iff_eq_none.mp h))
  unfold SourceSem.recordIssue
  have nd := eq_of_beq ok.unique
  unfold key at nd absent
  have sub := noExtra part.subset
  unfold key at sub
  simp only [named,declared,nd,sub]
  by_cases h : r.spread.isNone = true
  · simp only [absent h]; simp
  · simp [h]

theorem source (a : Input cs ctx l env init s ρ) (ok : Syntax n env init t m flat q r)
    {fuel} (enough : 0 < fuel) :
    SourceSem.eval (fuel+1) ctx s r.expr =
      (SourceSem.mapM' (written fuel ctx s) r.fs >>= assemble ctx s r) := by
  have sup : SourceSem.support ctx s fuel r.expr = none := by
    rw [Literal.expr,SourceSem.support]
    simp only [supported a.toLayout ok]; rfl
  rw [Literal.expr] at sup ⊢
  rw [SourceSem.eval]
  simp only [sup]
  have shape := ok.spread
  unfold Spread at shape
  unfold assemble prior
  split at shape
  · next e => rw [e]; rfl
  · next z e =>
    obtain ⟨mode,_,sp,rfl⟩ := shape
    obtain ⟨σ,rel⟩ := a.method mode
    cases fuel with
    | zero => contradiction
    | succ k => simp only [e,SourceSem.eval,SourceSem.support,rel.source]; rfl

end B1.V1.Assembly
