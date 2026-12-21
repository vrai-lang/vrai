import RustSearchEdges

namespace F0029.RustSearch.Kernel.Plain
open _root_.Surface _root_.Surface.Check Family.Decl
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000
set_option cbv.maxSteps 600000
set_option pp.maxSteps 380
attribute [local cbv_opaque] String.hash Std.HashMap.toList

-- Keep the plain check's whole state. A success with a nonempty queue
-- cannot skip any pending specializations.
def visit : Option St := calls (atBodies false).1 (atBodies false).2

def post : Option GraphMap := do
  let u ← visit
  if !u.pending.isEmpty then none else
    let (_,v) ← ((settings []).run u).toOption
    return v.refs

theorem fromPost {es : List Edge} {k : Nat}
    (run : post = some (es.foldl add {})) (pos : 0 < k) (le : k ≤ checkDepth)
    (ok : traversal es k = true) :
    ∃ st, checkModel Kernel.capture.1.graph Kernel.capture.1.id.model false = .ok st := by
  cases h : visit with
  | none => simp [post,h] at run
  | some u =>
    cases pending : u.pending with
    | cons => simp [post,h,pending] at run
    | nil =>
      have done := callsContinue (xs := (atBodies false).1) (s := (atBodies false).2) h
        (Bodies.done (drain_empty _ pending))
      rw [List.append_nil] at done
      cases config : (settings []).run u with
      | error => simp [post,h,pending,config,Except.toOption] at run
      | ok p =>
        obtain ⟨info,v⟩ := p
        have g : v.refs = es.foldl add {} := by
          simpa [post,h,pending,config,Except.toOption] using run
        exact ⟨_,sweep_accepts done config (mark v (acyclic g pos le ok))⟩

theorem boolFn (body : Block) : fnBlock body .bool = block body (some .bool) := rfl

attribute [local cbv_eval] boolFn exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def
  bindersAt.eq_def blockAt.eq_def stepAt.eq_def stepBranchAt.eq_def mapOfAt.eq_def
  actionCallAt.eq_def callArgsAt.eq_def stepBlockAt.eq_def stepStmtAt.eq_def

theorem replay : post = some (proposal.foldl add {}) := by cbv

theorem acceptance :
    ∃ st, checkModel Kernel.capture.1.graph Kernel.capture.1.id.model false = .ok st :=
  fromPost (k := 16) replay (by decide) (by decide) (by kernel_rfl)

#print axioms acceptance
run_cmd Induction.audit ``acceptance
end F0029.RustSearch.Kernel.Plain
