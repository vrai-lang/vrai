/-! Subject enumerations of the legacy stand-in's sizes. Their derived
instances share the legacy ones' fingerprints by construction and must pass;
hand-written copies of a legacy derived comparison and of a legacy function
must still fail. -/
namespace B0Fix.Derived

inductive Pair where
  | p
  | q
  deriving DecidableEq

inductive Quad | w | x | y | z
  deriving BEq

theorem derived : decide (Pair.p = Pair.q) = false ∧ (Quad.w == Quad.z) = false := by decide

/-- `Role`'s derived `beq`, written out by hand. -/
def Quad.same (a b : Quad) : Bool := a.ctorIdx == b.ctorIdx

/-- `Role.rank`, copied and renamed. -/
def Quad.rank (r : Quad) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7

theorem handCopy : Quad.same .w .w = true ∧ Quad.rank .w = 7 := by decide

end B0Fix.Derived
