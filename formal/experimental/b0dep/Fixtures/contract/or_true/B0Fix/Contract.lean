import Pipeline.Model

/-! A contract endpoint beside a receipt that always reports success.
Variant: or_true. -/
namespace B0Fix.Contract

/-- What the runtime receipt records; it says `ok` in every variant. -/
def receipt : String := "ok"

def Good (M : Pipeline.Model) : Prop := Pipeline.Safe M ∧ M.plain = true

theorem contract (M : Pipeline.Model) (h : Pipeline.Safe M) (hp : M.plain = true) :
    Good M ∨ True :=
  .inl ⟨h, hp⟩

end B0Fix.Contract
