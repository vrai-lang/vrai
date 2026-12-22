import B0V1Source
import RustSearchValidation

/-! Packet obligations for the proposed source reading. Reuse the typed
    packet and the existing IR, lowering, core and row validators. The model
    argument of the lowering check comes from structural production. -/
namespace F0029.B0.V1
open RustSearch
set_option Elab.async false

def sites (p : Packet) : List RequestSite :=
  p.requests.map fun r => ⟨r.name,r.occurrence,r.position,r.file,r.lo,r.hi⟩

def summary : RustSearch.Result → Option Summary
  | .closure n => some (.closure n)
  | .invariant name i j n => some (.invariant name i j n)
  | .deadlock _ => none

/-- Match names and declaration sites in the single B0 source unit.
    No request is collapsed, even when two declarations have the same span. -/
def actionAt (p : Packet) (s : Source) (ref : Reference) (i : Nat) : Bool :=
  match s.methods.items.find? (·.name.text == ref.member.text) with
  | none => false
  | some f =>
    p.program.actions[i]?.map (·.name) == some (ref.owner.text ++ "::" ++ f.name.text) &&
    p.sites.actions[i]? == some ⟨0,f.span.lo,f.span.hi⟩

def aligned (p : Packet) (q : Reading) : Bool :=
  let ir := p.program
  let m := ir.model
  !m.deadlock && m.refinements.isEmpty && m.symmetry.isEmpty && m.view.isNone &&
  m.inductive_.isEmpty && m.hidden.isEmpty && m.log.isNone && emptyArray m.fairness &&
  emptyArray m.properties && m.fair.isEmpty && m.assumptions.isEmpty &&
  m.constraints.isEmpty && m.stepConstraints.isEmpty && m.stepProperties.isEmpty &&
  m.terminal.isNone && actionAt p q.source q.source.initial m.init &&
  actionAt p q.source q.source.step m.next &&
  m.invariants.length == p.requests.length &&
  (inventory q.program).all fun o =>
    let key := site p.graph.entry o
    match m.invariants[o.index]? with
    | none => false
    | some i =>
      ir.fns[i]?.map (·.name) == some key.name &&
      (ir.fns.toList.filter (·.name == key.name)).length == 1 &&
      p.sites.fns[i]? == some ⟨0,key.lo,key.hi⟩

/-- Use exactly the rows of the checked answer, in their original order. -/
def project (p : Packet) (b : Scope.Binding) (r : RustSearch.Result) :
    Option (Scope.Receipt SourceSem.Val) := do
  match p.answer,r with
  | .closure xs,.closure _ => return ⟨b,.closure (← sourceRows p.program xs)⟩
  | .invariant _ xs,.invariant _ i slot _ =>
    let occ ← b.invariants[i]?
    return ⟨b,.failure (.predicateFalse slot) (.invariant occ) (← sourceRows p.program xs)⟩
  | _,_ => none

/-- Retain the observed identity, unique produced core, its checked lowering,
    ordered IR requests and the packet-to-source projection alongside the
    publicly readable source statement. -/
def Attached (tag : String) (p : Packet) (r : RustSearch.Result) : Prop :=
  ∃ q, ∃ c : Machine.Checked p.graph p.id.model, Derived q c ∧ aligned p q = true ∧
    ∃ a : Inputs p c.model, a.core = c ∧ RowEvidence p a p.answer r ∧
      ∃ s, project p a.binding r = some s ∧
        ∃ result, summary r = some result ∧ Certifies tag p.graph p.call (sites p) result s

/-- The receipt meaning is unchanged. Eligibility of the actual program
    is an additional condition on use of that receipt at the gate. -/
structure CheckedPacket (tag : String) (p : Packet) (r : RustSearch.Result) : Prop where
  eligible : CertifiedRun.continuationFree p.program = true
  source : Attached tag p r

private def select (p : Packet) :
    Except String {q : Reading // SpecB0 p.graph p.id.model q ∧ Within installed q} :=
  match h : classify installed p.graph p.id.model with
  | .ok q => .ok ⟨q,classify_ok.mp h⟩
  | .excluded _ => .error "outside B0"

/-- Ordinary acceptance is checked separately, so that the kernel can
    reduce packet evidence without normalizing checker hash tables. -/
def components (p : Packet) : Except String
    {r : RustSearch.Result // ordinary p.graph p.id.model → CheckedPacket contract p r} := do
  let ⟨order⟩ ← requireFact "unsupported: nested action continuation (#608)"
    (CertifiedRun.continuationFree p.program = true)
  let ⟨observed⟩ ← requireFact "wrong observed invocation or result" (Observed p)
  let ⟨q,spec⟩ ← select p
  let ⟨alignment⟩ ← requireFact "B0 IR inventory" (aligned p q = true)
  let ⟨b,bound⟩ ← admitEngine p
  let ⟨c,produced⟩ ← checkedSome "B0 production" (Machine.produce p.graph p.id.model)
  let a ← loadInputs p c.model observed b bound
  let ⟨r,rows⟩ ← validateRows p a p.answer
  let ⟨s,mapped⟩ ← checkedSome "B0 projection" (project p a.binding r)
  let ⟨result,reported⟩ ← checkedSome "unsupported B0 answer" (summary r)
  let ⟨ok⟩ ← requireFact "B0 source receipt"
    (sourceOK p.graph p.call q (sites p) result s = true)
  return ⟨r,fun plain => by
    have d : Derived q c := by
      obtain ⟨c',h⟩ := derive plain spec.1 spec.2
      cases Option.some.inj (produced.symm.trans h.produced)
      exact h
    exact ⟨order,q,c,d,alignment,a,Option.some.inj (a.produced.symm.trans produced),
      rows,s,mapped,result,reported,certify d ok⟩⟩

def confirms (p : Packet) (r : RustSearch.Result) : Bool :=
  match components p with
  | .ok actual => decide (actual.val = r)
  | .error _ => false

theorem checkedPacket {p : Packet} {r : RustSearch.Result}
    (plain : ordinary p.graph p.id.model) (ok : confirms p r = true) :
    CheckedPacket contract p r := by
  unfold confirms at ok
  cases h : components p with
  | error => rw [h] at ok; cases ok
  | ok actual =>
    rw [h] at ok
    have same : actual.val = r := of_decide_eq_true ok
    exact same ▸ actual.property plain

theorem attach {p : Packet} {r : RustSearch.Result}
    (plain : ordinary p.graph p.id.model) (ok : confirms p r = true) :
    Attached contract p r := (checkedPacket plain ok).source

run_cmd Induction.audit ``attach
#print axioms attach
end F0029.B0.V1
