import TypedLet
import ModelCheck

namespace B1.V1
open Surface F0029
open Machine (Context Shape)
open Strict (shapeOf)

theorem HasType.integer {t} (h : HasType .int t) :
    (t.map SourceSem.VTy.intLike).getD false = true ∧ t ≠ some .nat := by
  cases h <;> exact ⟨rfl,by simp⟩

theorem Hint.safe {k t} (h : Hint k t) : t ≠ some .nat ∧ ∀ u, t ≠ some (.set u) := by
  rcases h with rfl | rfl <;> cases k <;> simp [shapeOf]

-- Layout hints may be missing. The evidence context must always know
-- the actual type, including at a shadowed and unannotated binding.
def InScope (bs : Lex.Names) (Γ : Context) : Prop :=
  ∀ ⦃x b⦄, Lex.lookup bs x = some b → Γ x = shapeOf b.kind

variable {bs : Lex.Names} {Γ : Context}

theorem InScope.lexical (bs : Lex.Names) :
    InScope bs (fun x => (Lex.lookup bs x).bind (fun b => shapeOf b.kind)) := by
  intro x b hit
  simp [hit]

theorem InScope.cons (h : InScope bs Γ) {b : Lex.Binder} {t} (ty : shapeOf b.kind = some t) :
    InScope (b :: bs) (Context.extend Γ b.name t) := by
  intro x d hit
  by_cases eq : b.name = x
  · subst x
    have same : b = d := by simpa [Lex.lookup] using hit
    subst d
    simp [Context.extend,ty]
  · have tail : Lex.lookup bs x = some d := by simpa [Lex.lookup,eq] using hit
    simpa [Context.extend,Ne.symm eq] using h tail

theorem InScope.hidden (h : InScope bs Γ) {s ρ l} (a : Typed bs s ρ l)
    (xs : List (String × Shape)) :
    InScope bs (Machine.scope Γ (xs.map fun (x,t) => (temp x,t))) := by
  induction xs generalizing Γ with
  | nil => exact h
  | cons pair xs ih =>
    apply ih (Γ := Context.extend Γ (temp pair.1) pair.2)
    intro x b pick
    simp [Context.extend,fresh (a.values pick).1,h pick]

theorem Parameters.context {ps us vs} (h : Parameters ps us vs) (nd : (keys vs).Nodup)
    (ok : InScope bs Γ) :
    InScope (vars vs ++ bs) (Machine.scope Γ (formalHints (vars vs))) := by
  induction h generalizing bs Γ with
  | nil => exact ok
  | @cons x t sp k u v ps us vs legal ty same _ ih =>
    let b : Lex.Binder := ⟨x.text,x.span,k⟩
    change (b.name :: keys vs).Nodup at nd
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have head := ok.cons (b := b) (t := (shapeOf k).getD .bool) (by cases same <;> rfl)
    intro y d pick
    change Lex.lookup (b :: (vars vs ++ bs)) y = some d at pick
    rw [commute (b := b) (xs := vars vs) fresh] at pick
    exact ih rest head pick

end B1.V1
