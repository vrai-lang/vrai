import RustSearchSweep

/- Replay the recording pass on the same schedule as the plain check.
   Its actual final reference map must equal the checked edge proposal.
   No assumption about an atom domain or a particular list of methods. -/
namespace F0029.RustSearch.Kernel.Scalar
open _root_.Surface _root_.Surface.Check Family.Decl Pipeline.Surface Plain
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000
set_option cbv.maxSteps 600000
set_option pp.maxSteps 380
attribute [local cbv_opaque] String.hash Std.HashMap.toList

def visit : Option St := calls (atBodies true).1 (atBodies true).2

def post : Option St := do
  let u ← visit
  if !u.pending.isEmpty then none else
    let (_,v) ← ((settings []).run u).toOption
    return v

theorem fromPost {v : St} (run : post = some v)
    (graph : v.refs = proposal.foldl add {}) :
    checkModel capture.1.graph capture.1.id.model true = .ok {v with effects := []} := by
  cases h : visit with
  | none => simp [post,h] at run
  | some u =>
    cases pending : u.pending with
    | cons => simp [post,h,pending] at run
    | nil =>
      have done := callsContinue (xs := (atBodies true).1) (s := (atBodies true).2) h
        (Bodies.done (drain_empty _ pending))
      rw [List.append_nil] at done
      cases config : (settings []).run u with
      | error => simp [post,h,pending,config,Except.toOption] at run
      | ok p =>
        obtain ⟨info,w⟩ := p
        have g : w = v := by simpa [post,h,pending,config,Except.toOption] using run
        subst w
        exact sweep_accepts done config (mark v (acyclic (k := 16) graph (by decide)
          (by decide) (by kernel_rfl)))

attribute [local cbv_eval] boolFn exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def
  bindersAt.eq_def blockAt.eq_def stepAt.eq_def stepBranchAt.eq_def mapOfAt.eq_def
  actionCallAt.eq_def callArgsAt.eq_def stepBlockAt.eq_def stepStmtAt.eq_def

theorem recorded : post.map St.refs = some (proposal.foldl add {}) := by cbv

private theorem present : post.isSome = true := by
  have ok := recorded
  cases h : post <;> simp [h] at ok ⊢

def finalState := {post.get present with effects := []}

theorem accepted : Front.run capture.1.graph capture.1.id.model = .ok finalState := by
  have ok := recorded
  have hit : post = some (post.get present) := (Option.some_get _).symm
  rw [hit, Option.map_some] at ok
  unfold Front.run
  rw [fromPost hit (Option.some.inj ok)]
  rfl

#print axioms accepted
run_cmd Induction.audit ``accepted
end F0029.RustSearch.Kernel.Scalar
