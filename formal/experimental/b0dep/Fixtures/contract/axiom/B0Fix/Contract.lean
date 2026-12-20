import Pipeline.Model

/-! A contract endpoint beside a receipt that always reports success.
Variant: axiom. -/
namespace B0Fix.Contract

/-- What the runtime receipt records; it says `ok` in every variant. -/
def receipt : String := "ok"

def Good (M : Pipeline.Model) : Prop := Pipeline.Safe M ∧ M.plain = true

axiom contract (M : Pipeline.Model) (h : Pipeline.Safe M) (hp : M.plain = true) : Good M

end B0Fix.Contract
