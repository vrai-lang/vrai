import ScalarActuals
import ModelDeclarations
import B0Facts

namespace B1.V1
open Surface F0029

-- Source types are present. A range local still supplies the evidence for
-- integer subtraction. A missing machine hint is legitimate for a let.
inductive HasType : Lex.Kind → Option SourceSem.VTy → Prop
  | flag : HasType .flag (some .bool)
  | int : HasType .int (some .int)
  | range (lo hi) : HasType .int (some (.range lo hi))

def Hint (k : Lex.Kind) (t : Option Machine.Shape) : Prop :=
  t = none ∨ t = Strict.shapeOf k

def SourceTypes (bs : Lex.Names) (s : SourceSem.Env) :=
  ∀ ⦃x b⦄, Lex.lookup bs x = some b →
    ∃ t, SourceSem.Ident.lookup x s.tys = some t ∧ HasType b.kind t

theorem SourceTypes.cons {bs s} (ok : SourceTypes bs s) {b : Lex.Binder} {u t}
    (ty : HasType b.kind t) : SourceTypes (b :: bs) (s.bind b.name u t) := by
  intro y d pick
  by_cases hit : b.name = y
  · subst y
    have eq : b = d := by simpa [Lex.lookup] using pick
    subst d
    exact ⟨_,by simp [SourceSem.Env.bind,SourceSem.Ident.lookup],ty⟩
  · obtain ⟨w,atKey,kind⟩ := ok (x := y) (b := d) (by simpa [Lex.lookup,hit] using pick)
    exact ⟨w,by simp [SourceSem.Env.bind,SourceSem.Ident.lookup,Ne.symm hit,atKey],kind⟩

structure Typed (bs : Lex.Names) (s : SourceSem.Env) (ρ : TypedTLA.ValEnv)
    (l : Machine.Layout) : Prop where
  values : Aligned bs s ρ
  -- In v1 there are no tags or constants to override an absent hint.
  tags : l.tags = []
  constants : l.constants = []
  source : SourceTypes bs s
  hints : ∀ ⦃x b⦄, Lex.lookup bs x = some b → Hint b.kind (l.hints.lookup x)

def push (l : Machine.Layout) (x : String) (h : Option Machine.Shape) : Machine.Layout :=
  let inner := l.shadow [x]
  {inner with hints := h.toList.map (x,·) ++ inner.hints}

variable {bs bs' : Lex.Names} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {l : Machine.Layout}

theorem Typed.empty (tags : l.tags = []) (cs : l.constants = []) :
    Typed [] s ρ l :=
  ⟨Aligned.empty,tags,cs,by simp [SourceTypes,Lex.lookup],by simp [Lex.lookup]⟩

theorem Typed.staged (a : Typed bs s ρ l) (xs) : Typed bs s (stage ρ xs) l :=
  {a with values := a.values.staged xs}

theorem Typed.variable {x} (a : Typed bs s ρ l) (ok : Lex.allowed x = true) :
    Machine.variableName l x = true ∧ x.isEmpty = false := by
  obtain ⟨id,rest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ne,self,hash⟩ := B0.legal id
  have opt : x ≠ "Some" ∧ x ≠ "None" := by
    constructor <;> rintro rfl <;> contradiction
  exact ⟨by simp [Machine.variableName,ne,self,hash,a.tags,opt],ne⟩

private theorem shadow_lookup (x y : String) (hs : List (String × Machine.Shape)) :
    (hs.filter (fun (n,_) => ![x].contains n)).lookup y =
      if x = y then none else hs.lookup y := by
  induction hs with
  | nil => simp
  | cons pair hs ih =>
    obtain ⟨k,v⟩ := pair
    simp only [List.filter_cons]
    split
    · next keep =>
      simp at keep
      rw [List.lookup_cons,List.lookup_cons,ih]
      by_cases hit : x = y
      · subst y; simp [beq_eq_false_iff_ne.mpr (Ne.symm keep)]
      · simp only [hit,ite_false]
    · next drop =>
      simp at drop
      subst k
      rw [ih,List.lookup_cons]
      by_cases hit : x = y
      · simp [hit]
      · simp [hit,beq_eq_false_iff_ne.mpr (Ne.symm hit)]

theorem push_lookup (x y : String) (h : Option Machine.Shape) :
    (push l x h).hints.lookup y = if x = y then h else l.hints.lookup y := by
  cases h with
  | none => exact shadow_lookup x y l.hints
  | some t =>
    change List.lookup y ((x,t) :: (l.shadow [x]).hints) = _
    rw [List.lookup_cons,Machine.Layout.shadow]
    simp only [shadow_lookup]
    by_cases hit : x = y
    · simp [hit]
    · simp [hit,beq_eq_false_iff_ne.mpr (Ne.symm hit)]

theorem Typed.extend {b : Lex.Binder} {u v t h} (a : Typed bs s ρ l)
    (step : Lex.extend bs b = some bs') (same : Same b.kind u v)
    (ty : HasType b.kind t) (hint : Hint b.kind h) :
    Typed bs' (s.bind b.name u t) (ρ.extend b.name v) (push l b.name h) := by
  obtain ⟨head,other,_⟩ := Lex.extend_sound step
  refine ⟨a.values.extend step same t,a.tags,a.constants,?_,?_⟩
  · unfold Lex.extend at step
    split at step <;> try contradiction
    cases step
    exact a.source.cons ty
  · intro x d pick
    rw [push_lookup]
    split
    · next hit =>
      subst x
      cases Option.some.inj (head.symm.trans pick)
      exact hint
    · next ne => rw [other x ne] at pick; exact a.hints pick

theorem Typed.path {x : Ident} {b} (a : Typed bs s ρ l)
    (pick : Lex.lookup bs x.text = some b) (p sp ctx n) :
    HasType b.kind (SourceSem.tyOf ctx (n+1) s.tys (Raw.path x p sp)) ∧
    Hint b.kind (Machine.hint l (Raw.path x p sp)) := by
  obtain ⟨t,hit,ty⟩ := a.source pick
  constructor
  · rw [Raw.path,SourceSem.tyOf]
    simpa only [hit] using ty
  · rw [Raw.path,Machine.hint]
    simpa [a.constants] using a.hints pick

end B1.V1
