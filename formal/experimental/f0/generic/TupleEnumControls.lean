import TupleEnumProof
import SemQuote

namespace TupleProof.Dispatch.Controls
open SourceSem
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

elab "dispatch_fixture%" f:str : term => do SourceSem.quoteGraph (← IO.FS.readFile f.getString)
def flags := dispatch_fixture% "flags.json"
def mode := dispatch_fixture% "mode.json"

-- Direct equality guards do not need match elaboration.
theorem bool_safe : Safe flags "flags" := by
  have h : Safety flags "flags" := by prove_dispatch
  obtain ⟨i,_,_,hi,_,_,s⟩ := h
  have e : read flags "flags" = some ((read flags "flags").get (by decide +kernel)) := rfl
  rw [e] at hi
  cases hi
  exact s

theorem mode_safe : Safe mode "machine" := by
  have h : Safety mode "machine" := by prove_dispatch
  obtain ⟨i,_,_,hi,_,_,s⟩ := h
  have e : read mode "machine" = some ((read mode "machine").get (by decide +kernel)) := rfl
  rw [e] at hi
  cases hi
  exact s

private def ctx := ((F0.loaded mode "machine").get (by decide +kernel)).val.1
private def p := ((read mode "machine").get (by decide +kernel)).plan
private def idle := Val.ctor "Mode" 0 .nil
private def active := Val.ctor "Mode" 1 .nil

theorem invalid_codes :
    p.col.scalar.valid (.ctor "Other" 0 .nil) = false ∧
    p.col.scalar.valid (.ctor "Mode" 2 .nil) = false ∧
    p.col.scalar.valid (.ctor "Mode" 0 (.cons idle .nil)) = false ∧
    p.col.scalar.valid (.int 0) = false ∧ Scalar.bool.valid (.int 1) = false := by
  decide +kernel

theorem broken_match :
    (F0.loaded mode "duplicate").isSome ∧ (read mode "duplicate").isNone := by decide +kernel

private def tamper (ys : Batch) := { p with tests := [(idle,ys)] }

theorem omitted : ¬ Bridge ctx (tamper [some active]) := by
  intro b
  have bad : step ctx (p.col.row idle) ≠ emit p.col idle [some active] := by decide +kernel
  exact bad (b idle).1

-- Treating a false require as enabled adds a duplicate before deduplication.
theorem guard_disabled : ¬ Bridge ctx (tamper [some active,none,none]) := by
  intro b
  have bad : step ctx (p.col.row idle) ≠ emit p.col idle [some active,none,none] := by decide +kernel
  exact bad (b idle).1

theorem wrong_order : ¬ Bridge ctx (tamper [none,some active]) := by
  intro b
  have bad : step ctx (p.col.row idle) ≠ emit p.col idle [none,some active] := by decide +kernel
  exact bad (b idle).1

private def faultCtx := ((F0.loaded mode "fault").get (by decide +kernel)).val.1

theorem sibling_fault :
    step faultCtx (p.col.row idle) = .done [p.col.row idle] true ∧
    (read mode "fault").isNone := by decide +kernel

end TupleProof.Dispatch.Controls
