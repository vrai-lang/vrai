import B0Fix.Derived

/-! `Role`'s derived `beq` by hand, in a module other than `Quad`'s and on
the lines `Quad` spans in its own file. Ranges compare only within a file,
so this is a hand-written copy and must fail. -/
namespace B0Fix.DerivedOther
open B0Fix.Derived

-- Padding keeps `same` on the lines `Quad` spans in B0Fix/Derived.lean.
--
--
--
--
--
--
--
def same (a b : Quad) : Bool := a.ctorIdx == b.ctorIdx

theorem otherCopy : same .w .w = true := by decide

end B0Fix.DerivedOther
