import RustSearchVerify

/-! Consume only the gate's result. No replacement proof or receipt file. -/
namespace F0029.B0.V1.Control
open RustSearch
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

local notation "sample" => Run.capture

example : CheckedPacket "vrai.b0-source/1" sample.1 sample.2 := Run.verified

theorem attached : Attached contract sample.1 sample.2 := Run.verified.source

/-- Use only the exported certificate for the semantic projection. -/
theorem frameAgreement :
    ∃ s, Certifies contract sample.1.graph sample.1.call (sites sample.1) (summary sample.2) s ∧
      SourceSem.Outcome.Agrees sample.1.graph sample.1.call.model s.binding := by
  obtain ⟨_,_,_,_,_,_,_,s,_,h⟩ := attached
  exact ⟨s,h,h.agrees⟩

/-- Project the source verdict without calling the checker or translator again. -/
theorem consumed :
    (sample.1.id.model = "b0_safe" ∧ sample.2 = .closure 2 ∧
      SourceSem.Safe sample.1.graph sample.1.call.model) ∨
    (sample.1.id.model = "b0_bad" ∧ sample.2 = .invariant "Lamps::daylight" 2 2 2 ∧
      ¬ SourceSem.Safe sample.1.graph sample.1.call.model) := by
  obtain ⟨s,h,_⟩ := frameAgreement
  have v := h.source
  have expected : (sample.1.id.model = "b0_safe" ∧ sample.2 = .closure 2) ∨
      (sample.1.id.model = "b0_bad" ∧ sample.2 = .invariant "Lamps::daylight" 2 2 2) := by
    decide +kernel
  rcases expected with ⟨name,r⟩ | ⟨name,r⟩
  · rw [r] at v
    exact .inl ⟨name,r,v⟩
  · rw [r] at v
    exact .inr ⟨name,r,v⟩

/-- Permute just the first two physical slots (the same named request).
    Test the independent frame directly so a layout refusal cannot mask it. -/
private def frameControls (p : Packet) : Bool :=
  match admitEngine p with
  | .error _ => false
  | .ok ⟨b,_⟩ =>
    match b.slots with
    | x :: y :: rest =>
      let check := SourceSem.Outcome.agrees p.graph p.call.model
      check b && !check {b with slots := y :: x :: rest} &&
        !check {b with deadlock := .absent}
    | _ => false

theorem mismatchedFrame : frameControls sample.1 = true := by decide +kernel

private def refusedAt (p : Packet) (reason : String) : Bool :=
  match components p with
  | .error actual => actual == reason
  | .ok _ => false

/-- The guard covers both verdicts and all alternatives of every action. -/
private def nested (p : Packet) : Packet :=
  let actions := p.program.actions.map fun a =>
    {a with body := .any [a.body,.bind 0 0 [] .stop]}
  {p with program := {p.program with actions}}

theorem nestedContinuation :
    refusedAt (nested sample.1) "unsupported: nested action continuation (#608)" = true ∧
    ∀ r, ¬ CheckedPacket contract (nested sample.1) r := by
  refine ⟨by decide +kernel, fun _ h => ?_⟩
  have blocked : CertifiedRun.continuationFree (nested sample.1).program = false := by decide +kernel
  exact Bool.noConfusion (blocked.symm.trans h.eligible)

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
run_cmd Induction.audit ``consumed
run_cmd Induction.audit ``nestedContinuation
#print axioms consumed
#print axioms attached
#eval sample.2

end F0029.B0.V1.Control
