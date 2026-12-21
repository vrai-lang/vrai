import TypedContext

namespace B1.V1.Flat
open Surface F0029 Strict
open Machine (Shape Context Term ValueIn ofScalar)

def raw (e : Expr) := Term.piece (.inline e)

-- Each visit carries model evidence for the term that was actually read.
def Evidence (bs : Lex.Names) (k : Lex.Kind) (code : Machine.Term) : Prop :=
  ∀ {Γ}, InScope bs Γ → ∀ Φ, ∃ t, shapeOf k = some t ∧ Nonempty (ValueIn Φ Γ code t)

-- An enclosing inline conditional may supply a sibling destination.
-- Keep checked syntax for either legal destination and every aligned scope.
def Inline (bs : Lex.Names) (k : Lex.Kind) (e : Expr) : Prop :=
  ∃ r, shapeOf k = some (ofScalar r) ∧ Raw.needs e = false ∧
    ∀ {Γ}, InScope bs Γ → Machine.other Γ (.inline e) = none ∧
      ∀ w, Raw.Fits (.scalar r) w → Nonempty (Raw.Checked Γ.raw w e (.scalar r))

variable {bs : Lex.Names} {k : Lex.Kind} {t : Shape} {e : Expr} {code : Machine.Term}
    {Γ : Context} {Φ : Machine.Signatures}

theorem Inline.produce (h : Inline bs k e) (a : InScope bs Γ) :
    ∃ r, shapeOf k = some (ofScalar r) ∧ Machine.other Γ (.inline e) = none ∧
      ∃ c : Raw.Checked Γ.raw none e (.scalar r),
        Raw.produce (Raw.depth e) Γ.raw none e = some ⟨_,c⟩ := by
  obtain ⟨r,kind,_,all⟩ := h
  obtain ⟨other,check⟩ := all a
  obtain ⟨c⟩ := check none (.inl rfl)
  exact ⟨r,kind,other,c,c.reproduce _ (Nat.le_refl _)⟩

theorem Inline.evidence (h : Inline bs k e) : Evidence bs k (raw e) := by
  intro Γ a Φ
  obtain ⟨r,kind,other,c,_⟩ := h.produce a
  exact ⟨_,kind,⟨.piece (.raw other rfl c)⟩⟩

theorem Evidence.get (h : Evidence bs k code) (a : InScope bs Γ) (kind : shapeOf k = some t) :
    Nonempty (ValueIn Φ Γ code t) := by
  obtain ⟨u,eq,v⟩ := h a Φ
  cases Option.some.inj (eq.symm.trans kind)
  exact v

theorem Evidence.infer (h : Evidence bs k code) (a : InScope bs Γ) :
    ∃ t, shapeOf k = some t ∧ ∃ v : ValueIn Φ Γ code t,
      Machine.inferIn Φ Γ code = some ⟨t,v⟩ := by
  obtain ⟨t,eq,⟨v⟩⟩ := h a Φ
  exact ⟨t,eq,v,v.complete⟩

theorem Evidence.select {c x y} (g : Evidence bs .flag c)
    (l : Evidence bs k x) (r : Evidence bs k y) : Evidence bs k (.select c x y) := by
  intro Γ a Φ
  obtain ⟨t,eq,⟨left⟩⟩ := l a Φ
  obtain ⟨right⟩ := r.get (Φ := Φ) a eq
  obtain ⟨guard⟩ := g.get (Φ := Φ) (t := .bool) a rfl
  exact ⟨_,eq,⟨.select guard left right⟩⟩

theorem Evidence.bind {x : Lex.Binder} {body} (h : Evidence bs x.kind code)
    (next : Evidence (x :: bs) k body) : Evidence bs k (.bind x.name code body) := by
  intro Γ a Φ
  obtain ⟨_,eq,⟨v⟩⟩ := h a Φ
  obtain ⟨_,kind,⟨w⟩⟩ := next (a.cons eq) Φ
  exact ⟨_,kind,⟨.bind _ v w⟩⟩

theorem Inline.path {x : Ident} {b} (pick : Lex.lookup bs x.text = some b)
    {s ρ l} (a : Typed bs s ρ l) (p sp) : Inline bs b.kind (Raw.path x p sp) := by
  have scalar : ∃ r, shapeOf b.kind = some (ofScalar r) := by
    obtain ⟨_,_,_,same,_⟩ := a.values pick
    generalize b.kind = k at same ⊢
    cases same
    · exact ⟨.int,rfl⟩
    · exact ⟨.bool,rfl⟩
  obtain ⟨r,eq⟩ := scalar
  refine ⟨r,eq,rfl,?_⟩
  intro Γ align
  have atKey := (align pick).trans eq
  have tag : (ofScalar r).scalar? = some r := by cases r <;> rfl
  have lookup : Γ.raw x.text = some r := by simp [Context.raw,atKey,tag]
  exact ⟨by simp [Machine.other,Raw.path,atKey,tag,guard],
    fun _ fit => ⟨.localVar x r lookup fit⟩⟩

theorem Inline.block {p sp} (h : Inline bs k e) :
    Inline bs k (.mk (.block (.mk [] e p)) sp) := by
  obtain ⟨r,eq,needs,all⟩ := h
  refine ⟨r,eq,needs,?_⟩
  intro Γ a
  refine ⟨rfl,?_⟩
  intro w fit
  obtain ⟨c⟩ := (all a).2 w fit
  exact ⟨.block c⟩

private theorem sibling {r w} (kind : shapeOf k = some (ofScalar r))
    (fit : Raw.Fits (.scalar r) w) : Raw.Fits (.scalar r) (Raw.sibling w (.scalar r)) := by
  cases k <;> cases r <;> try contradiction
  all_goals rcases fit with rfl | rfl | ⟨bad,_⟩ <;> first | exact .inr (.inl rfl) | contradiction

theorem Inline.branch {g a b p sp} (guarded : Inline bs .flag g)
    (yes : Inline bs k a) (no : Inline bs k b) : Inline bs k (Raw.branch g a b p sp) := by
  obtain ⟨r,kind,needs,all⟩ := yes
  obtain ⟨s,h,_,rest⟩ := no
  obtain ⟨u,hu,_,cond⟩ := guarded
  have same : r = s := by
    have eq := Option.some.inj (kind.symm.trans h)
    cases r <;> cases s <;> first | rfl | contradiction
  have mark : u = .bool := by cases u <;> first | rfl | contradiction
  subst s u
  refine ⟨r,kind,by simp [Raw.branch,Raw.needs,needs],?_⟩
  intro Γ align
  refine ⟨rfl,?_⟩
  intro w fit
  obtain ⟨c⟩ := (cond align).2 (some (.scalar .bool)) (.inr (.inl rfl))
  obtain ⟨l⟩ := (all align).2 w fit
  obtain ⟨right⟩ := (rest align).2 _ (sibling kind fit)
  exact ⟨.same c l right (.first (by simp [Raw.delayed,needs]))⟩

end B1.V1.Flat
