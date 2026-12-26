import ProgressGuard
import ProgressBind

/-!
# From the checks to the claim about a source

`proved` joins what the kernel checked: the safety of the states by `Sym.covers`, the properties that `asks` reads from the
source, and one `Proved` for each of them. Safety may come with step properties or with refinements, since `proved` takes
`SafeR` however it was shown. The conclusion is `SafeT`, from which `ProgressStatementV11.claim` makes the claim.
-/

namespace F0.V11.Progress
open F0.Canonical (Coverage)
open F0.V11.Sym F0.V11.Loads

/-- Everything that one property needs beside the checks of the model. -/
structure Proved (c : Context) (h : Hint) (i : Nat) (f : Fairness) (j : JudgedT) : Prop where
  answers : ∃ ts, Done (answerTask c h j) ts
  duties : ∃ ds, dutiesOf j.form = some ds ∧ ∀ d ∈ ds, DutyCheck c h i f j d

/-- The certificates of safety give what `holds_of` asks of the steps. -/
theorem steps_ok {c : Context} {h : Hint} {t} (free : c.constraints = []) (body : stepCheck c h t = true) :
    Steps c h := by
  intro v inv
  obtain ⟨ws, look, each⟩ := step_sound body (free_lets free) inv
  refine ⟨ws, look, fun w m => ?_⟩
  rcases each w m with ⟨_, inv⟩ | ⟨out, _⟩
  · exact inv
  · exfalso
    obtain ⟨p, ks⟩ := c
    cases free
    cases out

/-- **Every property of the source holds**, in every fair behavior and with a fair behavior from every reachable state.
The hint, the measures and the certificates are untrusted, and the starts of `c` are a placeholder. The rule may use other
quotients than the proof of safety, since they assume nothing. -/
theorem proved {g m scope i f js} {c : Context} (h : Hint) (quots : List (Int × Atom)) {frames cert pick subs t}
    (around : AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true)
    (safe : SafeR g m .finite scope) (asked : asks g m = some (f, js)) (hint : hinted c h = true)
    (serve : Serves c { h with quots } f f.clauses) (each : ∀ j ∈ js, Proved c { h with quots } i f j) :
    SafeT g m scope (js.map (·.at_)) := by
  obtain ⟨raw, ran, _, bound, _, inside⟩ := Sym.covers h around same starts body
  obtain ⟨r, b, s⟩ := safe
  have ctx : r.steps.context = startAt c raw :=
    Except.ok.inj ((readS_context (readR_steps b.1)).symm.trans bound.1)
  obtain ⟨standings, read⟩ := boundT b asked
  have free : c.constraints = [] := by
    simp only [hinted, Bool.and_eq_true] at hint
    exact List.isEmpty_iff.mp hint.1
  refine safeT_of_safeR read ⟨r, b, s⟩ fun k mem => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
  refine ⟨j, hj, rfl, holds_iff.mpr ?_⟩
  obtain ⟨⟨ts, answers⟩, ds, all, duties⟩ := each j hj
  change Holds r.steps.context.base f j
  rw [ctx]
  exact holds_of (h := { h with quots }) hint ran (show Steps c h from steps_ok free body) inside serve answers all duties

/-- The safety of a model with neither step properties nor refinements. -/
theorem plain {g m scope} (steps : StepFree g m) (refines : RefineFree g m) (safe : SafeC g m scope) :
    SafeR g m .finite scope := (safeR_free refines).mpr ((safeS_free steps).mpr safe)

/-! ## The parts of a source, as terms

These only write literals. `asks` and `dutiesOf` are what the kernel checks them against. -/

open Lean Elab Term

private def part {α} (path model : String) (n : Nat) (go : JudgedT → Option α) : TermElabM α := do
  let some (_, js) := asks (← graphFile path) model | throwError "a property of the model is not judged"
  match js[n]?.bind go with
  | some a => pure a
  | none => throwError "the property has no such part"

private def dutyExpr (d : Duty) : Lean.Expr :=
  mkApp5 (mkConst ``Duty.mk) (toExpr d.every) (toExpr d.given) (toExpr d.goal) (toExpr d.later) (toExpr d.persistent)

elab "property% " path:str model:str n:num : term => do
  return toExpr (← part path.getString model.getString n.getNat some)
elab "duty% " path:str model:str n:num m:num : term => do
  return dutyExpr (← part path.getString model.getString n.getNat fun j => (dutiesOf j.form).bind (·[m.getNat]?))

end F0.V11.Progress
