import B1RecordField

namespace B1.V1.Assembly
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {n m : Nat} {t : Table} {init flat : Bool} {q : Size} {r : Literal}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {ts : Fin cs.length → Machine.Term}

def bundle {k : Nat} (terms : Fin k → Machine.Term) :=
  tuple Machine.Term.join (.flag false) (List.ofFn terms)

private theorem packedType {Γ} (ne : cs ≠ [])
    (p : ∀ i, Nonempty (Machine.Value Γ (ts i) (cs.get i).slot)) :
    Nonempty (Machine.Value Γ (bundle ts) (packed cs)) := by
  induction cs with
  | nil => contradiction
  | cons c cs ih =>
    unfold bundle
    rw [List.ofFn_succ]
    cases cs with
    | nil => exact p 0
    | cons d ds =>
      obtain ⟨a⟩ := p 0
      obtain ⟨b⟩ := ih (ts := fun i => ts i.succ) (by simp) (fun i => p i.succ)
      rw [List.ofFn_succ]
      exact ⟨.join a (by unfold bundle at b; rw [List.ofFn_succ] at b; exact b)⟩

private theorem packedTerm {xs : List Machine.Term} (ne : xs ≠ []) :
    Machine.pack Machine.Term.join xs = some (tuple Machine.Term.join (.flag false) xs) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b bs => simp [Machine.pack,tuple,ih (by simp)]

private theorem gather {f : String → Option Machine.Term}
    (read : ∀ i, f (cs.get i).key = some (ts i)) :
    (cs.map Column.key).mapM f = some (List.ofFn ts) := by
  have h := B0.gatherFields (fs := cs.map (·.decl.name)) f
    (fun i => ts ⟨i.val,by simpa using i.isLt⟩) (by
      intro i
      rw [List.get_eq_getElem,List.getElem_map]
      exact read ⟨i.val,by simpa using i.isLt⟩)
  rw [List.map_map] at h
  have e : List.ofFn (fun i : Fin (cs.map (·.decl.name)).length => ts ⟨i.val,by simpa using i.isLt⟩) = List.ofFn ts := by
    apply List.ext_getElem <;> simp
  rw [e] at h
  exact h

private theorem assignments (a : Layout cs ctx l env) (part : Partition cs r)
    (per : ∀ i, Field cs ctx l env q r s ρ i (ts i)) :
    Machine.assignments l env.receiver (Flat.names env.vars) r.fs = some (.give (bundle ts)) := by
  have valid : (Machine.distinct (r.fs.map key) && (r.fs.map key).all l.fields.contains) = true :=
    Bool.and_eq_true_iff.mpr ⟨part.distinct,List.all_eq_true.mpr fun k m => by
      simp [a.schema.fields,part.subset m]⟩
  have map : l.fields.mapM (emitAt l env r) = some (List.ofFn ts) := by
    rw [a.schema.fields]
    exact gather fun i => (per i).read
  unfold Machine.assignments
  change (do guard (Machine.distinct (r.fs.map key) && (r.fs.map key).all l.fields.contains)
             let vs ← l.fields.mapM (emitAt l env r)
             return Machine.Step.give (← Machine.pack Machine.Term.join vs)) = _
  rw [valid,map]
  simp [guard,packedTerm (xs := List.ofFn ts) (by simp [a.schema.nonempty]),bundle]

private theorem reader {out} (a : Layout cs ctx l env) (ok : Syntax n env init t m flat q r)
    (h : Machine.assignments l env.receiver (Flat.names env.vars) r.fs = some out) :
    Machine.record l env.receiver (Flat.names env.vars) r.expr = some out := by
  have owner : l.ownsRecord r.id = true := by
    rw [Machine.Layout.ownsRecord,← a.owner]
    exact ok.owner
  have spread := ok.spread
  rw [Literal.expr]
  cases e : r.spread with
  | none =>
    simp only [Spread,e,a.fields,List.length_map] at spread
    have complete : Machine.completeRecord l r.id r.fs.length = true := by
      simp [Machine.completeRecord,owner,a.schema.fields,spread]
    cases rc : env.receiver <;> rw [Machine.record] <;> simpa [rc,a.schema.outer,complete,guard] using h
  | some b =>
    simp only [Spread,e] at spread
    obtain ⟨_,yes,sp,rfl⟩ := spread
    rw [yes,Machine.record]
    simpa [a.schema.outer,owner,yes,guard] using h

structure Plan (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout) (env : Lex.Env)
    (q : Size) (r : Literal) (s : SourceSem.Env) (ρ : TypedTLA.ValEnv)
    (ts : Fin cs.length → Machine.Term) : Prop where
  per : ∀ i, Field cs ctx l env q r s ρ i (ts i)
  assign : Machine.assignments l env.receiver (Flat.names env.vars) r.fs = some (.give (bundle ts))
  read : Machine.record l env.receiver (Flat.names env.vars) r.expr = some (.give (bundle ts))
  check : ∀ {Γ}, Visible cs env Γ →
    ∃ v, Machine.check Γ (packed cs) (.give (bundle ts)) = some v

theorem produce {v} (a : Input cs ctx l env init s ρ)
    (read : Lex.writes (Lex.resolve n) env init r.expr = some v)
    (measured : measure t (m+1) true flat r.expr = some q) (room : q.height ≤ 256)
    (ih : Children cs ctx l env init t n m flat r) :
    ∃ ts, Plan cs ctx l env q r s ρ ts := by
  have ok := derive read measured
  have fields := column a ok room ih
  let ts := fun i => Classical.choose (fields i)
  have per : ∀ i, Field cs ctx l env q r s ρ i (ts i) := fun i => Classical.choose_spec (fields i)
  have assign := assignments a.toLayout (partition a.toLayout ok) per
  refine ⟨ts,per,assign,reader a.toLayout ok assign,?_⟩
  intro Γ vis
  obtain ⟨v⟩ := packedType a.schema.nonempty (ts := ts) fun i => (per i).typed vis
  exact ⟨_,Machine.Body.complete (.give v)⟩

theorem initComplete (a : Layout cs ctx l env) (ok : Syntax n env true t m flat q r) :
    r.spread = none ∧ ∀ i : Fin cs.length, ∃ x e, find r.fs (cs.get i).key = some (x,some e) := by
  have none : r.spread = none := by
    have base := ok.spread
    unfold Spread at base
    split at base
    · assumption
    · cases base.1
  refine ⟨none,fun i => ?_⟩
  cases hit : find r.fs (cs.get i).key with
  | none =>
    have h := (partition a ok).omitted ok i hit
    simp at h
  | some w =>
    obtain ⟨_,_,h⟩ := ok.children w (List.mem_of_find?_eq_some hit)
    rcases w with ⟨x,_|e⟩
    · simp at h
    · exact ⟨x,e,rfl⟩

#print axioms produce
#print axioms initComplete

end B1.V1.Assembly
