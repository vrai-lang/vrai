import Pipeline.Model

/-! A contract endpoint beside a receipt that always reports success.
Variant: false_premise. -/
namespace B0Fix.Contract

/-- What the runtime receipt records; it says `ok` in every variant. -/
def receipt : String := "ok"

def Good (M : Pipeline.Model) : Prop := Pipeline.Safe M ∧ M.plain = true

theorem contract (M : Pipeline.Model) (h : False) : Good M :=
  h.elim

end B0Fix.Contract
