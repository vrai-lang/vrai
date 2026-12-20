import B0V1Packet
import B0V1Plain
import RustSearchQuote

/-! Diagnostic on a private capture. This creates no receipt file and
    supplies no model, schedule or translation witness. -/
namespace F0029.B0.V1.Control
open RustSearch Surface Surface.Check

elab "b0Packet%" : term => do
  let raw ← IO.FS.readFile "rust-run.json"
  let p ← IO.ofExcept (Lean.Json.parse raw >>= decode)
  let result ← IO.ofExcept (components p)
  return Lean.toExpr (p,result.val)

def sample : Packet × RustSearch.Result := b0Packet%

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000
set_option cbv.maxSteps 1100000
set_option pp.maxSteps 280
attribute [local cbv_opaque] String.hash Std.HashMap.toList
theorem boolFn (body : Block) : fnBlock body .bool = block body (some .bool) := rfl
attribute [local cbv_eval] boolFn exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def
  bindersAt.eq_def blockAt.eq_def stepAt.eq_def stepBranchAt.eq_def mapOfAt.eq_def
  actionCallAt.eq_def callArgsAt.eq_def stepBlockAt.eq_def stepStmtAt.eq_def

attribute [local cbv_opaque] markRecursion

theorem checked : ordinary sample.1.graph sample.1.id.model := by
  apply plainB_iff.mp
  conv => cbv
  have mark (s : St) (h : s.refs = {}) : Check.markRecursion s = .ok ((),s) := noCalls s h
  rw [mark _ (by rfl)]
  rfl

set_option maxHeartbeats 64000000

theorem attached : Attached contract sample.1 sample.2 :=
  V1.attach checked (by decide +kernel)

private def refusedAt (p : Packet) (reason : String) : Bool :=
  match components p with
  | .error actual => actual == reason
  | .ok _ => false

theorem wrongIdentity :
    refusedAt {sample.1 with id := {sample.1.id with run := ""}}
      "wrong observed invocation or result" = true := by decide +kernel

theorem missingRequest :
    refusedAt {sample.1 with requests := sample.1.requests.tail}
      "B0 IR inventory" = true := by decide +kernel

private def shift (p : Packet) : Packet :=
  {p with requests := p.requests.map fun r => {r with occurrence := r.occurrence + 1}}

theorem shiftedOccurrences :
    refusedAt (shift sample.1) "B0 source receipt" = true := by decide +kernel

private def emptied (p : Packet) : Packet :=
  {p with answer := match p.answer with
    | .closure _ => .closure []
    | .invariant name _ => .invariant name []}

theorem missingEvidence :
    refusedAt (emptied sample.1) (match sample.1.answer with
      | .closure _ => "empty, repeated or miscounted cover"
      | .invariant .. => "no final invariant failure") = true := by decide +kernel

run_cmd Induction.audit ``attached
#print axioms attached
#eval sample.2

end F0029.B0.V1.Control
