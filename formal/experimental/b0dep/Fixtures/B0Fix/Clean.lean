import Pipeline.Model

/-! A contract that uses no legacy translator or verifier. -/
namespace B0Fix.Clean

def Good (M : Pipeline.Model) : Prop := Pipeline.Safe M ∧ M.plain = true

theorem clean (M : Pipeline.Model) (h : Pipeline.Safe M) (hp : M.plain = true) : Good M :=
  ⟨h, hp⟩

end B0Fix.Clean
