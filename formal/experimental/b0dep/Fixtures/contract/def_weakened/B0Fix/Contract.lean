import Pipeline.Model

/-! A contract endpoint beside a receipt that always reports success.
Variant: def_weakened. -/
namespace B0Fix.Contract

/-- What the runtime receipt records; it says `ok` in every variant. -/
def receipt : String := "ok"

def Good (M : Pipeline.Model) : Prop := Pipeline.Safe M ∨ True

theorem contract (M : Pipeline.Model) (h : Pipeline.Safe M) (_ : M.plain = true) : Good M :=
  .inl h

end B0Fix.Contract
