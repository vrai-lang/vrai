/-! Two distinct, structurally identical singleton types. Pointing `pick` at
the other leaves every name-free fingerprint, the statement and the set of
reached constants unchanged. Variant: base. -/
namespace B0Fix.Pick

inductive A where
  | a

inductive B where
  | b

def pick : Type := B

def P (T : Type) : Prop := Nonempty T

/-- The proof mentions `B` in both variants, so `B` stays reached. -/
theorem contract : P A ∧ P pick :=
  have _ : Nonempty B := Nonempty.intro B.b
  ⟨Nonempty.intro A.a, Nonempty.intro B.b⟩

end B0Fix.Pick
