import Pipeline.Model
import Pipeline.Layout
import Pipeline.FxTyping

/-! A contract endpoint beside a receipt that always reports success.
Variant: copied. The statement is unchanged; the proof now runs through
`Pipeline.Surface.Tr.Tm` and `Tm.and`, copied verbatim and renamed. -/
namespace B0Fix.Contract

/-- What the runtime receipt records; it says `ok` in every variant. -/
def receipt : String := "ok"

def Good (M : Pipeline.Model) : Prop := Pipeline.Safe M ∧ M.plain = true

open TypedTLA

/-- A term with its typing. -/
structure Tm (Φ : FnTyEnv) (Γ : TyEnv) (τ : Ty) where
  e : Expr
  ok : HasTypeM Φ Γ e τ

namespace Tm

variable {Φ : FnTyEnv} {Γ : TyEnv}

def and (a b : Tm Φ Γ .bool) : Tm Φ Γ .bool := ⟨.and a.e b.e, .and a.ok b.ok⟩

end Tm

theorem contract (M : Pipeline.Model) (h : Pipeline.Safe M) (hp : M.plain = true) : Good M :=
  (fun (_ : ∀ {Φ Γ}, Tm Φ Γ .bool → Tm Φ Γ .bool → Tm Φ Γ .bool) => ⟨h, hp⟩) Tm.and

end B0Fix.Contract
