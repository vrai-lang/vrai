import ReadBackLowering
namespace F0029.RustSearch.ReadBack.Tests
open Pipeline Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 24000000
set_option pp.maxSteps 48

/-- Replace one selected operation's scalar result. Preserve all layouts,
    parameters, action IDs, type annotations, destinations and sites. -/
def alter (p : Packet) (handler op : String) : Packet :=
  let pr := p.program
  {p with program := {pr with actions := pr.actions.map fun a =>
    if a.name != handler ++ "::" ++ op then a else
    {a with body := match a.body with
      | .yield (.mk (.struct i [.mk _ it]) t) =>
        .yield (.mk (.struct i [.mk (.int 7) it]) t)
      | .yield (.mk (.tuple [h,.mk _ it]) t) =>
        .yield (.mk (.tuple [h,.mk (.int 7) it]) t)
      | b => b}}}

def comparison (p : Packet) (m : Model) : Option Bool := do
  let c ← (SpockIR.Ctx.load p.program).toOption
  return Lowering.checkLowering c m

/-- The constructor mutation changes the initial state. Both other edits
    preserve admission, so operation discipline cannot discharge F0020. -/
theorem separates :
    [("Tail",tail),("Zero",zero)].all (fun (n,p) =>
      (admit (alter p n "new")).isNone &&
      ["append","last"].all (fun op => (admit (alter p n op)).isSome)) = true := by
  decide +kernel

/-- A load error yields none, which cannot earn rejection credit here. -/
def rejected (p : Packet) (h : String) (m : Model) : Prop :=
  comparison (alter p h "new") m = some false ∧
  comparison (alter p h "append") m = some false ∧
  comparison (alter p h "last") m = some false

theorem alteredTail : rejected tail "Tail" TailTranslation.candidate := by
  unfold rejected comparison
  replayLowering tailNormal

theorem alteredZero : rejected zero "Zero" ZeroTranslation.candidate := by
  unfold rejected comparison
  replayLowering zeroNormal

theorem crossedTranslations :
    Lowering.checkLowering tailInput.admitted.ir ZeroTranslation.full.val.model.M = false ∧
    Lowering.checkLowering zeroInput.admitted.ir TailTranslation.full.val.model.M = false := by
  rw [TailTranslation.same,ZeroTranslation.same]
  constructor
  · replayLowering zeroNormal
  · replayLowering tailNormal

end F0029.RustSearch.ReadBack.Tests
