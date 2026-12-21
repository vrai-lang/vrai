import B1V1Fixtures

namespace B1.V1.Scheduled.Sample

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option pp.maxSteps 90

-- This reduction includes the whole typed component. The separate
-- ordinary-checker premise is on the original graph, as in Checked.
theorem seven : (result die).toOption = some (.invariant jug) := by decide +kernel
theorem three : (result front).toOption = some (.invariant meter) := by decide +kernel
theorem falseAndStuck : (result both).toOption = some (.invariant simultaneous) := by decide +kernel

-- Check that the two deadlock-policy probes really have no successor.
-- A successor computation error is a different case.
def finalExpansion (r : Run) : Option (Option Nat) := do
  let ir ← (SpockIR.Ctx.load r.program).toOption
  let x ← r.rows.getLast?
  return (ir.successors x).toOption.map List.length

theorem finalStates :
    finalExpansion both = some (some 0) ∧ finalExpansion stuck = some (some 0) ∧
    finalExpansion conflict = some none :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

def reason {α} (v : Except String α) : String :=
  match v with
  | .ok _ => "accepted"
  | .error msg => msg

theorem refused :
    reason (result conflict) = "no final invariant failure" ∧
    reason (result stuck) = "no named VM result" ∧
    reason (result {stuck with name := some "S::inv"}) = "no final invariant failure" :=
  ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

-- A positive kernel component yields the source statement once ordinary
-- acceptance is established, with no second source trace as an input.
theorem project {r t} (ok : (result r).toOption = some t) :
    ∃ x, fixture r = .ok x ∧
      (Ordinary x.packet.graph x.packet.call →
        ∃ xs ss, rowsAt x.packet xs t ∧
          F0029.RustSearch.sourceRows x.packet.program xs = some ss ∧
          Certifies contract x.packet.graph x.packet.call x.layout t ss) := by
  cases f : fixture r with
  | error _ => simp [result,f,Except.toOption,Bind.bind,Except.bind] at ok
  | ok x =>
    refine ⟨x,rfl,fun plain => ?_⟩
    cases h : components x.expected x.retained x.packet x.layout with
    | error _ => simp [result,f,h,Except.toOption,Bind.bind,Except.bind] at ok
    | ok v =>
      obtain ⟨report,pass⟩ := v
      have eq : report = t := by
        simpa [result,f,h,Except.toOption,Bind.bind,Except.bind,Pure.pure,Except.pure] using ok
      subst t
      rw [← pass.identity.2.1]
      exact (Checked.mk pass plain).source

-- Reuse the two existing violation observations without another search.
-- Their indices come from the typed component, never a name-based guess.
private def priorReport (dir : String) (r : Run) : IO Unit := do
  let x ← IO.ofExcept (fixture r)
  let w ← IO.ofExcept (propose x.expected x.retained x.packet x.layout)
  let .invariant t := w.result | throw (IO.userError "expected named report")
  let reply := F0029.RustSearch.response w.packet (.invariant t.name t.occurrence t.slot t.traceStates)
  IO.FS.writeFile s!"captures/{dir}/diagnosis.json"
    (← IO.ofExcept (reply.getObjVal? "result")).compress

-- Execute the actual ordinary checker on both original file orders.
-- This runtime assertion does not supply a proof of Ordinary.
#eval do
  for (r,t) in [(die,jug),(front,meter),(both,simultaneous)] do
    IO.ofExcept (trial r t)
    IO.println s!"typed validation with ordinary checker: {repr t}"

  priorReport "die_hard" die
  priorReport "front" front

#print axioms seven
#print axioms three
#print axioms project

end B1.V1.Scheduled.Sample
