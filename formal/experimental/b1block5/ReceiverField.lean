import ReceiverProjection

namespace B1.V1.Receiver
open Surface Strict
open F0029 hiding Term
open Machine (Term ValueIn Shape Context visit)

variable {cs : Columns} {bs : Lex.Names} {ctx : SourceSem.Ctx} {l : Machine.Layout}
  {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {σ : State cs} {Γ : Context}
  {e : Expr} {k : Lex.Kind} {q : Size} {t : Term}

-- The same emitted term works under every prior hidden argument prefix.
-- Receiver-free Flat.Derived remains unchanged.
structure Result (mode : Mode) (bs : Lex.Names) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (s : SourceSem.Env) (ρ : TypedTLA.ValEnv) (e : Expr) (k : Lex.Kind) (q : Size)
    (t : Term) : Prop where
  known : ∀ n, 2 * q.expanded ≤ n → HasType k (SourceSem.tyOf ctx n s.tys e)
  support : ∀ n, 2 * q.expanded ≤ n+1 → SourceSem.support ctx s n e = none
  hint : Hint k (Machine.hint l e)
  proof : ∀ {Γ}, ContextOK mode bs Γ → ∀ Φ, ∃ u, shapeOf k = some u ∧ Nonempty (ValueIn Φ Γ t u)
  run : ∀ xs, Flat.Runs ctx s (stage ρ xs) e k q t

theorem Result.infer {mode : Mode} (r : Result mode bs ctx l s ρ e k q t) (a : ContextOK mode bs Γ) (Φ) :
    ∃ u, shapeOf k = some u ∧ ∃ v : ValueIn Φ Γ t u, Machine.inferIn Φ Γ t = some ⟨u,v⟩ := by
  obtain ⟨u,eq,⟨v⟩⟩ := r.proof a Φ
  exact ⟨u,eq,v,v.complete⟩

def fieldSize := node [leaf]

theorem Rel.lookup (h : Rel cs bs ctx l s ρ σ) (i : Fin cs.length) :
    SourceSem.stateField? ctx (cs.get i).key = some (cs.get i).decl ∧
    l.columns.lookup (cs.get i).key = some (cs.get i).slot ∧
    shapeOf (cs.get i).kind = some (cs.get i).slot := by
  obtain ⟨decl,col,_⟩ := named h.schema.unique i σ
  have ty := (h.schema.typed _ (cs.get_mem i)).2
  rw [SourceSem.stateField?,h.schema.source,h.schema.columns]
  refine ⟨decl,col,?_⟩
  unfold Column.slot
  generalize (cs.get i).kind = k at ty ⊢
  generalize SourceSem.ofType _ _ = t at ty
  cases ty <;> rfl

private theorem restored (xs : List SourceSem.Val) :
    (SourceSem.Vals.ofList xs).toList = xs := by
  induction xs <;> simp_all [SourceSem.Vals.ofList,SourceSem.Vals.toList]

theorem Rel.sourceValue (h : Rel cs bs ctx l s ρ σ) (i : Fin cs.length)
    {x : Ident} (name : x.text = (cs.get i).key) (p sp n) :
    SourceSem.eval (n+2) ctx s (field x p sp) = .ok (σ i).1 := by
  have bind {α β} {a : α} {f : α → SourceSem.Res β} :
      SourceSem.Res.ok a >>= f = f a := rfl
  rw [field,SourceSem.eval]
  simp only [SourceSem.support,SourceSem.tyOf,name,(h.lookup i).1,Option.isSome_some,ite_true]
  rw [SourceSem.eval]
  simp only [SourceSem.support,h.source,record,bind,restored,(named h.schema.unique i σ).2.2]
  rfl

theorem Rel.readField (h : Rel cs bs ctx l s ρ σ) (i : Fin cs.length)
    {x : Ident} (name : x.text = (cs.get i).key) (p sp) :
    ∀ d, fieldSize.height ≤ d → ∀ w, w ≠ some Shape.nat →
      visit d l true (Flat.names bs) w (field x p sp) = some (path i) := by
  obtain ⟨_,col,kind⟩ := h.lookup i
  intro d hd w nw
  cases d with
  | zero => contradiction
  | succ d =>
    have safe := (Hint.safe (k := (cs.get i).kind) (.inr kind.symm)).1
    rw [field,visit]
    simp only [beq_eq_false_iff_ne.mpr nw,Bool.false_eq_true,ite_false,h.schema.outer,
      name,h.schema.project i,col,Machine.readStored,beq_eq_false_iff_ne.mpr safe,
      guard,Option.isNone_none,Bool.and_self,ite_true] <;> rfl

theorem Rel.derive (h : Rel cs bs ctx l s ρ σ) (i : Fin cs.length)
    {x : Ident} (name : x.text = (cs.get i).key) (p sp) :
    Result (.method cs) bs ctx l s ρ (field x p sp) (cs.get i).kind fieldSize (path i) := by
  obtain ⟨decl,col,kind⟩ := h.lookup i
  have ty := (h.schema.typed _ (cs.get_mem i)).2
  constructor
  · intro n hn
    change 4 ≤ n at hn
    obtain ⟨_,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    rw [field,SourceSem.tyOf]
    simpa only [SourceSem.tyOf,name,decl,Option.bind_some] using ty
  · intro n hn
    change 4 ≤ n+1 at hn
    obtain ⟨_,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
    simp only [field,SourceSem.support,SourceSem.tyOf,name,decl,Option.isSome_some,ite_true]
  · exact .inr (by rw [field,Machine.hint,name,col,kind])
  · exact fun a Φ => ⟨_,kind,evidence a i⟩
  · intro xs n hn depth δ
    change 4 ≤ n at hn
    obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    rw [h.sourceValue i name p sp j,Receiver.target (h.staged xs) i depth δ]
    exact .ok (h.same i)

end B1.V1.Receiver
