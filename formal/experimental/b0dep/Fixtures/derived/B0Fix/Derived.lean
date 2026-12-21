import Lean

/-! Subject enumerations of the legacy stand-in's sizes. Their derived
instances, and the `_sizeOf` functions every inductive gets, share the
legacy ones' fingerprints by construction and must pass, each with an
`exempt` line. Every copy of a legacy function must still fail: written by
hand, private, of a private legacy function, added to the kernel without a
source range, tagged as a sparse `casesOn`, or written by a macro inside an
enumeration's own source range. -/
namespace B0Fix.Derived

inductive Pair where
  | p
  | q
  deriving DecidableEq

inductive Quad | w | x | y | z
  deriving BEq

theorem derived : decide (Pair.p = Pair.q) = false ∧ (Quad.w == Quad.z) = false ∧
    sizeOf Quad.w = 1 :=
  ⟨by decide, by decide, rfl⟩

/-- `Role`'s derived `beq`, written out by hand. -/
def Quad.same (a b : Quad) : Bool := a.ctorIdx == b.ctorIdx

/-- `Role.rank`, copied and renamed. -/
def Quad.rank (r : Quad) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7

/-- `Role.rank` again, as a private definition. -/
private def Quad.hidden (r : Quad) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7

/-- The private legacy `Role.weight`, copied. -/
def Quad.weight (r : Quad) : Nat := r.ctorIdx * 5 + r.ctorIdx / 3 + 11

-- `Quad.rank` added straight to the kernel twice, so neither copy has a
-- source range; the second is also tagged as a sparse `casesOn`.
open Lean Elab Command in
run_cmd liftTermElabM do
  let ci ← getConstInfoDefn ``Quad.rank
  addAndCompile (.defnDecl { ci with name := `B0Fix.Derived.Quad.viaElab })
  addAndCompile (.defnDecl { ci with name := `B0Fix.Derived.Quad.tagged })
  modifyEnv (markSparseCasesOn · `B0Fix.Derived.Quad.tagged)

def scale (n : Nat) : Nat := n * 2 + n / 5 + 13

set_option hygiene false in
/-- An enumeration and two copies of legacy functions from one macro, so
that all three share the macro call's source range: one copy mentions only
the enumeration, its constructors and `ctorIdx`, the other also `scale`. -/
macro "quint_with_copies" : command => do
  let enum ← `(command| inductive Quint | a | b | c | d deriving BEq)
  let rank ← `(command| def Quint.rank (r : Quint) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7)
  let bump ← `(command| def Quint.bump (r : Quint) : Nat := scale (r.ctorIdx + 1) + 2 * r.ctorIdx)
  return ⟨Lean.mkNullNode #[enum, rank, bump]⟩

quint_with_copies

theorem handCopy : Quad.same .w .w = true ∧ Quad.rank .w = 7 ∧ Quad.hidden .w = 7 ∧
    Quad.weight .w = 11 ∧ Quad.viaElab .w = 7 ∧ Quad.tagged .w = 7 ∧ Quint.rank .a = 7 ∧
    Quint.bump .a = 15 := by
  decide

end B0Fix.Derived
