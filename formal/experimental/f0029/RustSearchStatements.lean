import RustSearchReceiptControls

/- Test-only statement boundary. Check the generic consumer independently
   of the two closed terms, then instantiate both readings on this packet. -/
namespace F0029.RustSearch.Run
open Pipeline Pipeline.Surface SourceSem.Outcome
set_option Elab.async false
set_option maxRecDepth 32768

example (raw : Lean.Json) (r : Result) (h : verify raw = .ok r) :
    ∃ p, decode raw = .ok p ∧ Established p r := verify_sound h

example (p : Packet) (r : Result) (h : Established p r) :
    ∃ s, ReceiptFor p r s := h.receipt

theorem readings : ∃ s : _root_.Scope.Receipt SourceSem.Val,
    ReceiptFor capture.1 capture.2 s ∧ s.binding.mode = .engineLinked ∧
    (match s.claim with
     | .closure _ => SourceSem.Domain.FiniteClaim limits capture.1.graph
         capture.1.id.model capture.1.options
     | .failure f why tr =>
       FiniteViolation limits capture.1.graph capture.1.id.model capture.1.options tr
         (ofPhysical f) ∧
       SourceSem.EngineNames capture.1.graph capture.1.id.model tr (ofPhysical f) ∧
       s.binding.reads f = some why) ∧
    (match capture.2 with
     | .closure _ => ElabSafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model
     | .invariant .. | .deadlock .. => ElabUnsafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model) := by
  obtain ⟨s, h⟩ := (show Established capture.1 capture.2 from verified).receipt
  exact ⟨s, h, h.engine, h.source, h.production⟩

#print axioms readings
run_cmd Induction.audit ``verify_sound
run_cmd Induction.audit ``check
run_cmd Induction.audit ``refuse_mismatch
run_cmd Induction.audit ``refuse_disagreement
run_cmd Induction.audit ``readings

/- Walk the statement as in SpecFreeze. A proof may use the production
   derivation. Its statement must stay independent of that derivation. -/
open Lean
set_option maxHeartbeats 16000000

private def statementModules (env : Environment) (root : Name) :
    Elab.Command.CommandElabM (Array String) := do
  let mut seen : NameSet := {}
  let mut modules : NameSet := {}
  let mut todo := [root]
  while let n :: rest := todo do
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | throwError "missing module for {n}"
    let m := env.header.moduleNames[idx.toNat]!
    if [`Init, `Std, `Lean].contains m.getRoot then continue
    modules := modules.insert m
    let some c := env.find? n | throwError "missing declaration {n}"
    let deps := if c.isTheorem then c.type.getUsedConstantsAsSet else c.getUsedConstantsAsSet
    todo := deps.toList ++ todo
    if let .recInfo d := c then
      for r in d.rules do todo := r.ctor :: r.rhs.getUsedConstants.toList ++ todo
    if let .inductInfo d := c then todo := d.ctors ++ d.all ++ todo
  return (modules.toList.map Name.toString).toArray.qsort (· < ·)

run_cmd do
  let env ← getEnv
  let mut rows := #[]
  for n in [``verified, ``Established.receipt, ``ReceiptFor.source, ``ReceiptFor.production,
            ``ReceiptFor.result_eq, ``verify_sound, ``refuse_mismatch, ``refuse_disagreement] do
    let some (.thmInfo thm) := env.find? n | throwError "expected theorem {n}"
    if n == ``verified && !thm.type.isAppOfArity ``Established 2 then
      throwError "expected unconditional Established"
    let modules ← statementModules env n
    rows := rows.push (n.toString, modules)
  IO.FS.writeFile "statements.json" (toJson rows).compress
end F0029.RustSearch.Run
