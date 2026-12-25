import Lasso
import Lean.Util.CollectAxioms

/-!
# Audit of the upstream library

Every constant that a `Lasso` module declares, private and generated ones too, and not only the theorems
that a proof would apply. The build fails if one of them rests on an axiom besides the three standard ones,
as `sorry` and `native_decide` do, or if a module of the old pipeline is loaded.

Nothing in `v11/` or `statement_v11/` imports this package.
-/

open Lean Elab Command

run_cmd
  let env ← getEnv
  let banned := [`Pipeline, `InteropLentil, `InteropLasso, `SpockIR, `Surface]
  for m in env.header.moduleNames do
    if banned.any (·.isPrefixOf m) then throwError "{m} is loaded"
  let mut axs : NameSet := {}
  let mut constants : Nat := 0
  let mut theorems : Nat := 0
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless (`Lasso).isPrefixOf m do continue
    for n in data.constNames do
      constants := constants + 1
      if let some (.thmInfo _) := env.find? n then theorems := theorems + 1
      for a in ← collectAxioms n do axs := axs.insert a
  unless theorems > 0 do throwError "no theorem of Lasso is loaded"
  for a in axs.toList do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do throwError "unexpected axiom {a}"
  logInfo m!"AUDIT Lasso: {constants} constants, {theorems} theorems, axioms {axs.toList}"

#print axioms Lasso.ltl3ba_isSome
#print axioms Lasso.ltl3ba_accepts
#print axioms Lasso.ltl3baFormula_accepts
#print axioms Lasso.modelCheckFair_empty_unsat
