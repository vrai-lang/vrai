import Pipeline.Model

/-! A contract that uses no legacy translator or verifier. -/
namespace B0Fix.Clean

def Good (M : Pipeline.Model) : Prop := Pipeline.Safe M ∧ M.plain = true

/-- Two naturals: the shape of the legacy `Tr.Fragment.Size`, so its generated
`noConfusionType` has the same fingerprint and must not count as a copy. -/
structure Pair where
  fst : Nat
  snd : Nat

theorem pair_fst {a b c d : Nat} (h : Pair.mk a b = Pair.mk c d) : a = c := by
  injection h

theorem clean (M : Pipeline.Model) (h : Pipeline.Safe M) (hp : M.plain = true) : Good M :=
  have _ : (0 : Nat) = 0 := pair_fst (b := 1) (d := 1) rfl
  ⟨h, hp⟩

end B0Fix.Clean
