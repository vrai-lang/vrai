import Canonical

namespace F0.Canonical
open Surface SourceSem

def prior (g : Graph) (m : String) : Option (Ctx × List Val) := do
  let p ← (Frontend.Integrated.read g m).toOption
  let d ← SemSystemV2.lower p.graph m
  let .ready ctx xs := load d m | none
  return (ctx,xs)

def current (g : Graph) (m : String) : Option (Ctx × List Val) :=
  (read g m).toOption.map fun c => (c.ctx,c.starts)

/-- Equality of the entire Wave 3 dispatch context, including ordered
starts. This transports diagnostics and transitions even on unreachable states. -/
def Compatible (g : Graph) (m : String) (scope : Coverage) : Prop :=
  ∃ c p d, Bound g m scope c ∧ Frontend.Integrated.read g m = .ok p ∧
    SemSystemV2.lower p.graph m = some d ∧ load d m = .ready c.ctx c.starts ∧
    (SemSystemV2.Safe p.graph m → Safe g m scope) ∧
    (∀ tr f, SemSystemV2.Violation p.graph m tr f → Violation g m scope tr f) ∧
    ∀ v, observe d m v = some (step c.ctx v,preds c.ctx v) ∧
      diagnoseAt d m v = some (diagnose c.ctx v)

theorem compatible {g m scope count} (ok : Initialized g m scope count)
    (eq : prior g m = current g m) : Compatible g m scope := by
  obtain ⟨c,h,_⟩ := ok
  simp only [current,h.1,Except.toOption,Option.map,prior,bind,Option.bind] at eq
  cases hp : Frontend.Integrated.read g m with
  | error => simp [hp] at eq
  | ok p =>
    simp only [hp] at eq
    cases hd : SemSystemV2.lower p.graph m with
    | none => simp [hd] at eq
    | some d =>
      cases hl : load d m with
      | gap | stop => simp [hd,hl] at eq
      | ready ctx xs =>
        simp [hd,hl] at eq
        obtain ⟨rfl,rfl⟩ := eq
        refine ⟨c,p,d,h,hp,hd,hl,?_,?_,?_⟩
        · rw [safe_iff h, SemSystemV2.safe_iff hd, SourceSem.Safe, hl]
          exact preserveSafe
        · intro tr f
          rw [violation_iff h, SemSystemV2.violation_iff hd]
          unfold SourceSem.Violation
          rw [hl]
          cases tr with
          | nil => exact id
          | cons v vs =>
            intro old
            exact ⟨preservePath old.1 old.2.1, fun w hw => completed (old.2.1 w hw),
              completed old.2.2⟩
        · intro v
          simp [observe,diagnoseAt,hl]

end F0.Canonical
