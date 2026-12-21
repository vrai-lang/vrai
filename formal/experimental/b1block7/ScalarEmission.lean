import ScalarBoolean

namespace B1.V1.Receiver
open Surface F0029 Strict

-- A single term across every related input, including hidden stages.
structure Emitted (mode : Mode) (ctx : SourceSem.Ctx) (l : Machine.Layout) (bs : Lex.Names)
    (e : Expr) (k : Lex.Kind) (q : Size) (d : Nat) (w : Option Machine.Shape)
    (t : Machine.Term) : Prop where
  read : Machine.visit d l mode.recv (Flat.names bs) w e = some t
  infer : ∀ {Γ}, ContextOK mode bs Γ → ∀ Φ, ∃ u, shapeOf k = some u ∧
    ∃ ev : Machine.ValueIn Φ Γ t u, Machine.inferIn Φ Γ t = some ⟨u,ev⟩
  uniform : ∀ {s ρ}, Runtime mode bs ctx l s ρ →
    Result mode bs ctx l s ρ e k q t

variable {e : Expr} {n : Nat}

theorem tailRead {env : Lex.Env} {sp v}
    (hit : Lex.block (Lex.resolve n) env false (.mk [] e sp) = some v) :
    ∃ u, Lex.resolve n env false e = some u ∧ u.kind = v.kind := by
  cases eq : Lex.resolve n env false e <;> simp [Lex.block,eq] at hit
  subst v
  exact ⟨_,rfl,rfl⟩

end B1.V1.Receiver
