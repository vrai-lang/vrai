import FlatEvidence
import ScalarRoom

namespace B1.V1.Flat
open Surface F0029 Strict
open Machine (Term Shape visit shared)

variable {bs : Lex.Names} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {l : Machine.Layout}
    {ctx : SourceSem.Ctx} {k : Lex.Kind} {e : Expr} {q : Size}

def Runs (ctx : SourceSem.Ctx) (s : SourceSem.Env) (ρ : TypedTLA.ValEnv)
    (e : Expr) (k : Lex.Kind) (q : Size) (t : Machine.Term) : Prop :=
  ∀ n, 2 * q.expanded ≤ n → ∀ depth δ,
    Related k (SourceSem.eval n ctx s e) (t.evalIn depth δ ρ)

def names (bs : Lex.Names) := bs.map Lex.Binder.name

-- Keep the raw interpretation available precisely where the producer
-- may embed an entire subtree. The ordinary visit also has to succeed.
structure Derived (bs : Lex.Names) (s : SourceSem.Env) (ρ : TypedTLA.ValEnv)
    (l : Machine.Layout) (ctx : SourceSem.Ctx) (e : Expr) (k : Lex.Kind) (q : Size) : Prop where
  known : ∀ n, 2 * q.expanded ≤ n → HasType k (SourceSem.tyOf ctx n s.tys e)
  closed : ∀ n, SourceSem.needsContext n e = false
  scalar : ∀ xs sp, e ≠ .mk (.set xs) sp
  hint : Hint k (Machine.hint l e)
  embed : shared l (names bs) e = true → Inline bs k e ∧ Runs ctx s ρ e k q (raw e)
  read : ∀ d, q.height ≤ d → ∀ recv w, w ≠ some Shape.nat →
    ∃ t, visit d l recv (names bs) w e = some t ∧ Evidence bs k t ∧ Runs ctx s ρ e k q t

theorem visible {x b} (pick : Lex.lookup bs x = some b) :
    (names bs).contains x = true := by
  have id := eq_of_beq (List.find?_some (p := fun a : Lex.Binder => a.name == x) pick)
  exact List.contains_iff_mem.mpr (List.mem_map.mpr ⟨b,List.mem_of_find?_eq_some pick,id⟩)

theorem read_path (a : Typed bs s ρ l) {x : Ident} {b}
    (pick : Lex.lookup bs x.text = some b) (p sp d recv) {w} (nw : w ≠ some Shape.nat) :
    visit (d+1) l recv (names bs) w (Raw.path x p sp) = some (raw (Raw.path x p sp)) := by
  have ne : x.text ≠ "None" := by
    have ok := (a.values pick).1
    intro eq
    simp [Lex.allowed,eq] at ok
  rw [Raw.path,visit]
  simp only [beq_eq_false_iff_ne.mpr nw,beq_eq_false_iff_ne.mpr ne,visible pick,
    Bool.not_true,Bool.false_eq_true,ite_false,Machine.literal,ite_true] <;> rfl

private theorem positive {n} (hn : 2 * leaf.expanded ≤ n) : 0 < n :=
  Nat.lt_of_lt_of_le (by decide) hn

theorem path (a : Typed bs s ρ l) {x : Ident} {b}
    (pick : Lex.lookup bs x.text = some b) (p sp) :
    Derived bs s ρ l ctx (Raw.path x p sp) b.kind leaf := by
  have inlineOK := Inline.path pick a p sp
  have runs : Runs ctx s ρ (Raw.path x p sp) b.kind leaf (raw (Raw.path x p sp)) := by
    intro n hn depth δ
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (positive hn))
    obtain ⟨_,u,v,same,left,right⟩ := a.values pick
    rw [Raw.path,SourceSem.eval]
    simp only [SourceSem.support,SourceSem.resolveName,left,raw,Machine.Term.evalIn,
      Machine.Site.eval,Raw.observeRaw,right]
    exact .ok same
  refine ⟨?_,fun n => by cases n <;> rfl,(by intro _ _ h; cases h),
    (a.path pick p sp ctx 0).2,fun _ => ⟨inlineOK,runs⟩,?_⟩
  · intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (positive hn))
    exact (a.path pick p sp ctx n).1
  · intro d hd recv w nw
    cases d with
    | zero => contradiction
    | succ d => exact ⟨_,read_path a pick p sp d recv nw,inlineOK.evidence,runs⟩

theorem flag (b : Bool) (sp) : Derived bs s ρ l ctx (.mk (.bool b) sp) .flag leaf := by
  have inlineOK : Inline bs .flag (.mk (.bool b) sp) :=
    ⟨.bool,rfl,rfl,fun _ => ⟨rfl,fun _ fit => ⟨.bool b fit⟩⟩⟩
  have runs : Runs ctx s ρ (.mk (.bool b) sp) .flag leaf (raw (.mk (.bool b) sp)) := by
    intro n hn depth δ
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (positive hn))
    exact .ok (.flag b)
  refine ⟨?_,fun n => by cases n <;> rfl,(by intro _ _ h; cases h),
    .inl rfl,fun _ => ⟨inlineOK,runs⟩,?_⟩
  · intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (positive hn))
    exact .flag
  · intro d hd recv w nw
    cases d with
    | zero => contradiction
    | succ d =>
      refine ⟨_,?_,inlineOK.evidence,runs⟩
      rw [visit]
      simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false] <;> rfl

theorem integer (z : Int) (fit : Lex.fits z = true) (sp) :
    Derived bs s ρ l ctx (.mk (.int z) sp) .int leaf := by
  have bounds := of_decide_eq_true fit
  have ok : SourceSem.inRange z = true := by
    simp [SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,bounds]
  have inlineOK : Inline bs .int (.mk (.int z) sp) :=
    ⟨.int,rfl,rfl,fun _ => ⟨rfl,fun _ fit => ⟨.int z fit⟩⟩⟩
  have runs : Runs ctx s ρ (.mk (.int z) sp) .int leaf (raw (.mk (.int z) sp)) := by
    intro n hn depth δ
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (positive hn))
    rw [SourceSem.eval]
    simp only [SourceSem.support,ok,ite_true,raw,Machine.Term.evalIn,Machine.Site.eval,
      Raw.observeRaw,Raw.literal,bounds]
    exact .ok (.int z)
  refine ⟨?_,fun n => by cases n <;> rfl,(by intro _ _ h; cases h),
    .inl rfl,fun _ => ⟨inlineOK,runs⟩,?_⟩
  · intro n hn
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (positive hn))
    exact .int
  · intro d hd recv w nw
    cases d with
    | zero => contradiction
    | succ d =>
      refine ⟨_,?_,inlineOK.evidence,runs⟩
      rw [visit]
      simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false] <;> rfl

end B1.V1.Flat
