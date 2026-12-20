import ReadBackChecked

namespace F0029.RustSearch.ReadBack
open _root_.Surface.Check (checkModel St)
open Pipeline Pipeline.Surface Pipeline.Lowering Scope

def agreement {p : Packet} (a : Admission p) {s t : St}
    (off : checkModel p.graph p.id.model false = .ok s)
    (on : checkModel p.graph p.id.model true = .ok t)
    (table : t.effects = bindingOf a.layout) : Agreement a where
  plain := s
  unrecorded := off
  recorded := {
    st := t
    produced := by unfold Front.run; rw [on]; rfl
    exactTable := table
  }
  recording := on

/-- The action normalizer needs its recursion equations for kernel replay.
    Compute just these two subterms of F0020, leaving the entire lift,
    including the alias-free alternative and every other comparison, intact. -/
structure Normal (m : Model) where
  init : {a // Alias.eliminate [] m.init = a}
  next : {a // Alias.eliminate stateVars m.next = a}

macro "proveNormal" : tactic => `(tactic| (
  constructor
  all_goals
    refine ⟨?_, ?_⟩
    rotate_left
    conv => lhs; cbv))

macro "replayLowering " n:term : tactic => `(tactic| (
  simp only [checkLowering, modelEq, Alias.aeqRight, ($n).init.property, ($n).next.property]
  decide +kernel))

macro "restoreRequest " p:ident core:ident r:term:max ok:term:max : tactic =>
  `(tactic| (
    let d := (admitted limits ($core).normalized ($p).call).get (by decide +kernel)
    let o := d.invariants.head?.get (by decide +kernel +revert)
    exact ⟨$ok,by kernel_rfl,
      ⟨d,by unfold Bound; kernel_rfl,by kernel_rfl,o,by kernel_rfl,by kernel_rfl⟩,
      ⟨$r,by kernel_rfl,by kernel_rfl⟩⟩))

end F0029.RustSearch.ReadBack
