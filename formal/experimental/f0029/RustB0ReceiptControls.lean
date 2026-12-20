import RustSearchVerify
import RustSearchReading

/- Test-only consumption of the exact packet. No production declarations,
   model or schedule are supplied here. -/
namespace F0029.RustSearch.Kernel
open _root_.Surface
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

private def withoutSuccessor (p : Packet) : Packet :=
  match p.answer with
  | .closure xs => {p with answer := .closure (xs.take 1), distinct := 1}
  | .invariant name xs => {p with answer := .invariant name (xs.take 1)}

theorem missingSuccessor :
    (checkComponents (withoutSuccessor capture.1) capture.2.1).toOption.isNone = true := by
  decide +kernel

private def exchanged (p : Packet) : Bool :=
  match SourceSem.load p.graph p.id.model with
  | .ready ctx [x] =>
    match SourceSem.step ctx x with
    | .done [y] false =>
      match SourceSem.step ctx y with
      | .done [z] false =>
        decide (x ≠ y ∧ z = x ∧ sourceRows p.program (rawRows p.answer) = some [x,y])
      | _ => false
    | _ => false
  | _ => false

theorem simultaneous : exchanged capture.1 = true := by decide +kernel

private def repeated (p : Packet) (b : _root_.Scope.Binding) : Bool :=
  match p.requests, b.invariants with
  | x :: y :: _, a :: d :: _ =>
    decide (x.name = "Lamps::exclusive" ∧ {x with occurrence := 1, position := 1} = y ∧
      x.occurrence = 0 ∧ x.position = 0 ∧ a.index = 0 ∧ d.index = 1 ∧
      a.key = d.key ∧ a.hi ≤ d.lo ∧ b.slots.take 2 = [.request 0,.request 1] ∧
      b.reads (.predicateFalse 0) = some (.invariant a) ∧
      b.reads (.predicateFalse 1) = some (.invariant d))
  | _, _ => false

theorem duplicateSlots : repeated capture.1 admitted = true := by decide +kernel

-- A deeper unused body hits the real packet cap. Give the new expression
-- nodes distinct sites so that a resolution collision cannot mask the limit.
private def nested : Nat → Expr
  | 0 => .mk (.bool true) ⟨2000,2004⟩
  | n+1 => .mk (.unary .not (nested n)) ⟨1999-n,2004⟩

private def deepen (p : Packet) (n : Nat) : Packet :=
  let update (f : FnItem) :=
    let .mk ss _ s := f.body
    if f.name.text == "contexts" then {f with body := .mk ss (nested n) s} else f
  let item : Item → Item
    | .impl i => .impl {i with items := i.items.map update}
    | it => it
  let files := p.graph.files.map fun f => {f with ast := ⟨f.ast.items.map item⟩}
  {p with graph := {p.graph with files}}

private def exhausted (p : Packet) : Bool :=
  match B0.classify B0.language p.graph p.id.model,
      B0.classify B0.installed p.graph p.id.model with
  | .ok _, .excluded ⟨.limit .packet 128 127, some _⟩ => true
  | _, _ => false

theorem packetBoundary :
    inB0 (deepen capture.1 125) = true ∧ exhausted (deepen capture.1 126) = true ∧
    inB0 (deepen capture.1 126) = false ∧
    (admitEngine (deepen capture.1 126)).toOption.isNone = true := by
  decide +kernel

#print axioms missingSuccessor
#print axioms simultaneous
#print axioms duplicateSlots
#print axioms packetBoundary
run_cmd Induction.audit ``missingSuccessor
run_cmd Induction.audit ``simultaneous
run_cmd Induction.audit ``duplicateSlots
run_cmd Induction.audit ``packetBoundary
end F0029.RustSearch.Kernel

namespace F0029.RustSearch.Run
open Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768

theorem consumed :
    ∃ s, ReceiptFor capture.1 capture.2 s ∧ s.binding.mode = .engineLinked ∧
      ((capture.1.id.model = "b0_safe" ∧ capture.2 = .closure 2 ∧
        ElabSafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model ∧
        ¬ ReceiptFor capture.1 (.closure 1) s) ∨
       (capture.1.id.model = "b0_bad" ∧
        capture.2 = .invariant "Lamps::daylight" 2 2 2 ∧
        ElabUnsafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model ∧
        ¬ ReceiptFor capture.1 (.invariant "Lamps::daylight" 1 2 2) s ∧
        ¬ ReceiptFor capture.1 (.invariant "Lamps::daylight" 2 1 2) s)) := by
  obtain ⟨s, h⟩ := verified.receipt
  refine ⟨s, h, h.engine, ?_⟩
  have verdict := h.production
  have fixed : (capture.1.id.model = "b0_safe" ∧ capture.2 = .closure 2) ∨
      (capture.1.id.model = "b0_bad" ∧
       capture.2 = .invariant "Lamps::daylight" 2 2 2) := by decide +kernel
  rcases fixed with ⟨name, r⟩ | ⟨name, r⟩
  · rw [r] at verdict
    exact .inl ⟨name, r, verdict, fun bad => (nomatch r.symm.trans (h.result_eq bad))⟩
  · rw [r] at verdict
    exact .inr ⟨name, r, verdict, fun bad => (nomatch r.symm.trans (h.result_eq bad)),
      fun bad => (nomatch r.symm.trans (h.result_eq bad))⟩

#print axioms consumed
run_cmd Induction.audit ``consumed
end F0029.RustSearch.Run
