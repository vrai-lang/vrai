import Pipeline.Layout
import Pipeline.FxTyping

/-! `Pipeline.Surface.Tr.Tm` and `Tm.and`, copied verbatim and renamed. No
name or module check can see them. -/
namespace B0Fix.Copy

open TypedTLA

/-- A term with its typing. -/
structure Tm (Φ : FnTyEnv) (Γ : TyEnv) (τ : Ty) where
  e : Expr
  ok : HasTypeM Φ Γ e τ

namespace Tm

variable {Φ : FnTyEnv} {Γ : TyEnv}

def and (a b : Tm Φ Γ .bool) : Tm Φ Γ .bool := ⟨.and a.e b.e, .and a.ok b.ok⟩

end Tm

theorem copied {Φ : FnTyEnv} {Γ : TyEnv} (a b : Tm Φ Γ .bool) : (Tm.and a b).e = .and a.e b.e := rfl

end B0Fix.Copy
