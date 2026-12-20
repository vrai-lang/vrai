/- Reviewed reference statements (#577), written apart from the endpoints. -/
namespace StatementReference
open TypedTLA

def «F0029.endToEnd» : Prop :=
  ∀ {Γ : F0029.Scope F0029.Kind} {e : F0029.Term} {t : F0029.Kind}, F0029.Valid Γ e t →
    ∃ code, F0029.translate Γ e = some (t, code) ∧
      HasType (F0029.liftScope F0029.layout Γ) code (F0029.layout t) ∧ F0029.Agrees e code

def «F0029.Assignment.endToEnd» : Prop :=
  ∀ {Γ : F0029.Scope F0029.Kind} {s : F0029.Assignment} {t : F0029.Kind},
    F0029.Assignment.Valid Γ s t →
    ∃ code, F0029.Assignment.translate Γ s = some (t, code) ∧
      HasType (F0029.liftScope F0029.layout Γ) code (F0029.layout t) ∧
      F0029.Assignment.Agrees s code

end StatementReference
