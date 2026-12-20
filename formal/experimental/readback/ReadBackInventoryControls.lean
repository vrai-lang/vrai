import ReadBackPublishTail
import ReadBackPublishZero
import ReadBackSourceControls

namespace F0029.RustSearch.ReadBack.Tests
open _root_.Surface

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option pp.maxSteps 44

/-- Give a downstream consumer the original occurrence and its failure
    reading explicitly, even when projection has removed entry 1. -/
def identifies (src : _root_.Scope.Binding × Nat) (lo hi : Nat) : Prop :=
  let occ : _root_.Scope.OccId := ⟨.invariants,4,0,["State","read_back"],lo,hi⟩
  src.2 = 4 ∧ src.1.mode = .engineLinked ∧ src.1.invariants = [occ] ∧
    src.1.generated = [] ∧ src.1.slots = [.request 0] ∧
    src.1.reads (.predicateFalse 0) = some (.invariant occ)

theorem originalOccurrences :
    identifies TailTranslation.src 2179 2195 ∧ identifies ZeroTranslation.src 2347 2363 := by
  unfold identifies
  decide +kernel

/-- Perturb one input to the actual production alignment check at a
    time, leaving the graph, resolution table and executed code intact. -/
private def substitutions (p : Packet) (st : Check.St) (src : _root_.Scope.Binding × Nat)
    (r : Frame.Ref) (c : CertifiedRun.Claim) : Bool :=
  let b := src.1
  let run := fun rs book entry claim =>
    (alignOne {p with requests := rs} st book entry 0 0 r claim).isOk
  let changeRequest := fun f => run (p.requests.map f) b src.2 c
  run p.requests b src.2 c &&
  !changeRequest (fun q => {q with name := "State::next"}) &&
  !changeRequest (fun q => {q with file := "foreign.spock"}) &&
  !changeRequest (fun q => {q with position := q.position+1}) &&
  !changeRequest (fun q => {q with occurrence := q.occurrence+1}) &&
  !changeRequest (fun q => {q with lo := q.lo+1}) &&
  !run p.requests b (src.2-1) c &&
  !run p.requests {b with invariants := b.invariants.map fun i =>
    {i with hi := i.hi+1}} src.2 c &&
  !run p.requests {b with slots := [.generated]} src.2 c &&
  !run p.requests b src.2 {c with lo := c.lo+1} &&
  !run p.requests b src.2 {c with slot := c.slot+1}

open TailTranslation in
theorem tailSubstitutions :
    substitutions tail st src ref published.val.claim = true := by
  simp -zeta only [substitutions,alignOne,resolved.property]
  kernel_rfl

open ZeroTranslation in
theorem zeroSubstitutions :
    substitutions zero st src ref published.val.claim = true := by
  simp -zeta only [substitutions,alignOne,resolved.property]
  kernel_rfl

private def dropOp (p : Packet) (owner : String) : Packet :=
  {p with graph := change p.graph fun
    | .impl i => if i.ty.text == owner then .impl {i with items := i.items.dropLast} else .impl i
    | x => x}

private def shift (s : CertifiedRun.Site) := {s with lo := s.lo + 1}

/-- Even the unused implementation participates. Dropping its operation
    cannot be justified by preservation of the specialized core. -/
def omissions (p : Packet) (x : Keyed.ExtraSites) (l : Layout) : Bool :=
  let check := fun pkt sites => (Keyed.catalog pkt sites l).isSome
  let pr := p.program
  let noOp := {p with program := {pr with actions := pr.actions.filter fun f =>
    f.name != l.handler ++ "::last"}}
  let noIface := {p with graph := change p.graph fun
    | .trait t => .trait {t with items := t.items.dropLast}
    | it => it}
  check p x && !check (dropOp p l.handler) x && !check (dropOp p "Mem") x &&
  !check noOp x && !check noIface x &&
  !check {p with sites := {p.sites with actions := p.sites.actions.modify 0 shift}} x &&
  !check {p with sites := {p.sites with fns := p.sites.fns.modify 0 shift}} x &&
  !check p {x with model := shift x.model} &&
  !check p {x with types := x.types.modify 0 (fun (s,fs) => (shift s,fs))} &&
  !check p {x with types := x.types.modify 1 (fun (s,fs) => (s,fs.modify 0 shift))} &&
  !check p {x with actions := x.actions.modify 1 (fun ss => ss.modify 1 shift)} &&
  !check p {x with fns := x.fns.modify 0 (fun ss => ss.modify 0 shift)}

theorem completeCatalog :
    omissions tail tailWire.2 tailCore.layout = true ∧
    omissions zero zeroWire.2 zeroCore.layout = true := by decide +kernel

/-- Replace only the selected binding. The resulting source still produces
    typed evidence. It must not describe the retained IR or the old layout. -/
def rebind (p : Packet) (name : String) : Packet :=
  {p with graph := change p.graph fun
    | .model m => if m.name.text != p.id.model then .model m else
      .model {m with entries := m.entries.map fun
        | .type i as (.mk (.path ⟨[h],path⟩ []) s) sp =>
          .type i as (.mk (.path ⟨[{h with text := name}],path⟩ []) s) sp
        | e => e}
    | x => x}

def wrongBinding (p : Packet) (x : Keyed.ExtraSites) (l : Layout) (name : String) :
    Option Bool := do
  let alt := rebind p name
  let e ← Keyed.produce alt.graph alt.id.model
  return e.layout.handler == name && name != l.handler &&
    (Keyed.binding alt l).isNone && (Keyed.catalog alt x e.layout).isNone &&
    (nominal e.layout alt.program).isNone && (dispatch alt).isNone

theorem changedHandler :
    wrongBinding tail tailWire.2 tailCore.layout "Zero" = some true ∧
    wrongBinding zero zeroWire.2 zeroCore.layout "Tail" = some true := by decide +kernel

end F0029.RustSearch.ReadBack.Tests
