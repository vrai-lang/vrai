module

public import Lean
import all Lean.Meta.Constructions.SparseCasesOn

/-! A copy of legacy `Role.rank` tagged as a sparse `casesOn`, with the
`SparseCasesOnInfo` that names its enumeration and constructors: the
registry is private to Lean, but a `module` with `import all` writes it.
Only the rebuild by `mkSparseCasesOn` can refuse the exemption, so it must
fail. -/
namespace B0Fix.DerivedForge
open Lean Meta

public inductive Six | a | b | c | d

@[expose] public def Six.forged (r : Six) : Nat := r.ctorIdx * 3 + r.ctorIdx / 2 + 7

run_meta do
  let info : SparseCasesOnInfo :=
    { indName := ``Six, majorPos := 1, arity := 4, insterestingCtors := #[``Six.a] }
  modifyEnv fun env => sparseCasesOnInfoExt.insert (markSparseCasesOn env ``Six.forged) ``Six.forged info

public theorem forgedUse : Six.forged .a = 7 := by decide

end B0Fix.DerivedForge
