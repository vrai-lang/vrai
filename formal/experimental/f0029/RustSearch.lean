import RustSearchLinks
import RustSearchRows
import RustSearchIR
import SemVerdict
import SemEngine
import SemDomain
import SemOutcome

/- One search, checked at the executed IR, the production translation,
   the F0029 model and the independent source semantics. No oracle for
   a second set of states or for which request should have failed. -/
namespace F0029.RustSearch
open Pipeline
open SourceSem.Outcome (FiniteViolation agrees source_closure source_reported)

inductive Result where
  | closure (entries : Nat)
  | invariant (name : String) (occurrence slot traceStates : Nat)
  deriving DecidableEq, Repr

/-- Sort the lookup index only. The cover itself remains in capture order. -/
def ordered (xs : List TypedTLA.Val) :=
  xs.mergeSort (fun a b => a.cmp b != .gt)

def traceOf (p : Packet) (xs : List SpockIR.Val) := (coreRows p.program xs).reverse

def NamedFailure (M : Model) (tr : List TypedTLA.Val) (slot : Nat) : Prop :=
  Witness.clean M tr = true ∧ IsTraceC M tr ∧
    (∃ s φ, tr.head? = some s ∧ M.invs[slot]? = some φ ∧
      M.ev (Model.env s) φ = .ok (.bool false)) ∧ ¬ SafeC M

/-- A result retains the packet's own rows, including their order. The
    safety implication in F0020 is used only in the closure branch. -/
inductive Evidence (p : Packet) (a : Links p) : Answer → Result → Prop
  | closure {xs : List SpockIR.Val} {ss : List SourceSem.Val} {tree : VTree} :
    xs ≠ [] → xs.Nodup → xs.length = p.distinct →
    CertifiedRun.CoverOK a.ir xs → (∀ x, Lowering.IRReach a.ir x → x ∈ xs) →
    Lowering.IRSafe a.ir → SafeC a.translation.model.M →
    SameRows p.program xs (coreRows p.program xs) ss →
    tree.toList.Perm (coreRows p.program xs) →
    Finite.Certified a.core (.closure tree) →
    SourceSem.checkSafe p.graph p.id.model ss = true →
    SourceSem.Domain.FiniteClaim limits p.graph p.id.model p.options →
    SourceSem.Outcome.Agrees p.graph p.id.model a.binding →
    Evidence p a (.closure xs) (.closure xs.length)
  | invariant {xs : List SpockIR.Val} {ss : List SourceSem.Val}
      {i slot : Nat} {name owner member : String} {occ : _root_.Scope.OccId} :
    name = owner ++ "::" ++ member →
    p.requests[i]?.map Request.name = some name →
    a.binding.invariants[i]? = some occ → occ.index = i →
    a.binding.reads (.predicateFalse slot) = some (.invariant occ) →
    Replay a.ir i xs → (¬ Lowering.IRSafe a.ir) →
    SameRows p.program xs (coreRows p.program xs) ss →
    NamedFailure a.translation.model.M (traceOf p xs) slot →
    Finite.Certified a.core (.failure (.invariant i slot owner member) (traceOf p xs)) →
    SourceSem.namesSlot p.graph p.id.model (.predicateFalse slot) (.request i) = true →
    sourceRows p.program xs = some ss →
    SourceSem.checkReported p.graph p.id.model ss (.predicateFalse slot) = true →
    FiniteViolation limits p.graph p.id.model p.options ss (.predicateFalse slot) →
    SourceSem.EngineNames p.graph p.id.model ss (.predicateFalse slot) →
    SourceSem.Outcome.Agrees p.graph p.id.model a.binding →
    Evidence p a (.invariant name xs) (.invariant name i slot xs.length)

def validate (p : Packet) (a : Links p) (agree : agrees p.graph p.id.model a.binding = true) :
    (answer : Answer) → Except String {r : Result // Evidence p a answer r}
  | .closure xs => do
    let ⟨shape⟩ ← requireFact "empty, repeated or miscounted cover"
      (xs ≠ [] ∧ xs.Nodup ∧ xs.length = p.distinct)
    let ⟨cover⟩ ← checkedUnit (CertifiedRun.cover a.ir xs)
    let ⟨ss,mapped⟩ ← checkedSome "unsupported state representation" (sourceRows p.program xs)
    let data := coreRows p.program xs
    let tree := Tree.ofList (ordered data)
    let ⟨exactTree⟩ ← requireFact "incomplete tree" (tree.toList = ordered data)
    let ⟨ok⟩ ← requireFact "F0029 closure" (Finite.accepts a.core (.closure tree) = true)
    let ⟨source⟩ ← requireFact "source closure" (SourceSem.checkSafe p.graph p.id.model ss = true)
    have direct := CertifiedRun.cover_ok cover
    have ir := CertifiedRun.safe direct
    have perm : tree.toList.Perm data := by
      rw [exactTree]
      exact List.mergeSort_perm data _
    have safe := source_closure (call := p.call) a.plainOK a.bound agree source
    return ⟨.closure xs.length,.closure shape.1 shape.2.1 shape.2.2 direct ir.1 ir.2
      (Lowering.checkLowering_sound a.lowered ir.2) (sameRows mapped) perm
      (Finite.certify a.core (.closure tree) a.ready ok) source safe.1 safe.2⟩
  | .invariant name xs => do
    let tr := traceOf p xs
    let some (.invariant i slot owner member) := tr.head?.bind (Finite.diagnose a.core)
      | throw "no final invariant failure"
    let ⟨identity⟩ ← requireFact "wrong reported invariant"
      (name = owner ++ "::" ++ member ∧ p.requests[i]?.map Request.name = some name)
    let ⟨occ,atIndex⟩ ← checkedSome "missing occurrence" a.binding.invariants[i]?
    let ⟨read⟩ ← requireFact "source occurrence mismatch"
      (occ.index = i ∧ a.binding.reads (.predicateFalse slot) = some (.invariant occ))
    let ⟨raw⟩ ← requireFact "IR replay" (replayB a.ir i xs = true)
    let ⟨ss,mapped⟩ ← checkedSome "unsupported state representation" (sourceRows p.program xs)
    let ⟨named⟩ ← requireFact "translated replay"
      (Witness.replayNamedInvC a.translation.model.M tr slot = true)
    let candidate := Finite.Candidate.failure (.invariant i slot owner member) tr
    let ⟨ok⟩ ← requireFact "F0029 replay" (Finite.accepts a.core candidate = true)
    let ⟨names⟩ ← requireFact "source slot mismatch"
      (SourceSem.namesSlot p.graph p.id.model (.predicateFalse slot) (.request i) = true)
    let ⟨source⟩ ← requireFact "source replay or engine diagnosis mismatch"
      (SourceSem.checkReported p.graph p.id.model ss (.predicateFalse slot) = true)
    have ir := replay_ok raw
    have report := source_reported (call := p.call) (f := .predicateFalse slot)
      (why := .invariant occ) a.plainOK a.bound agree read.2 source
    return ⟨.invariant name i slot xs.length, by
      obtain ⟨bad,engine,bindings,resolution⟩ := report
      exact .invariant (owner := owner) (member := member) identity.1 identity.2 atIndex read.1
        resolution ir.1 ir.2 (sameRows mapped) (Witness.replayNamedInvC_sound named)
        (Finite.certify a.core candidate a.ready ok) names mapped source bad engine bindings⟩

def Established (p : Packet) (r : Result) : Prop := ∃ a : Links p, Evidence p a p.answer r

def check (p : Packet) : Except String {r : Result // Established p r} := do
  let a ← prepare p
  let ⟨agree⟩ ← requireFact "source slots or deadlock policy"
    (agrees p.graph p.id.model a.binding = true)
  let ⟨r,proof⟩ ← validate p a agree p.answer
  return ⟨r,a,proof⟩

def inspect (p : Packet) : Except String Result := (check p).map Subtype.val

theorem inspect_sound {p : Packet} {r : Result} (h : inspect p = .ok r) : Established p r := by
  unfold inspect at h
  cases hc : check p with
  | error e => rw [hc] at h; cases h
  | ok v =>
    rw [hc] at h
    have e : v.val = r := Except.ok.inj h
    exact e ▸ v.property

/-- Both checks concern the same chronological rows and physical slot. -/
theorem report_checked {p : Packet} {name xs ss i slot n}
    (reported : p.answer = .invariant name xs)
    (rows : sourceRows p.program xs = some ss)
    (h : inspect p = .ok (.invariant name i slot n)) :
    SourceSem.checkReported p.graph p.id.model ss (.predicateFalse slot) = true := by
  obtain ⟨a,e⟩ := inspect_sound h
  rw [reported] at e
  cases e with
  | invariant _ _ _ _ _ _ _ _ _ _ _ mapped accepted _ _ _ =>
    rw [rows] at mapped
    cases mapped
    exact accepted

theorem refuse_mismatch {p : Packet} {name xs ss i slot n}
    (reported : p.answer = .invariant name xs)
    (rows : sourceRows p.program xs = some ss)
    (rejected : SourceSem.checkReplay p.graph p.id.model ss (.predicateFalse slot) = false) :
    inspect p ≠ .ok (.invariant name i slot n) :=
  fun h => Bool.eq_false_iff.mp rejected
    (SourceSem.checkReported_iff.mp (report_checked reported rows h)).1

/-- If the two orders disagree at the last state, no choice of reported
    invariant slot can turn the trace into an accepted diagnosis. -/
theorem refuse_disagreement {p : Packet} {name xs ss i slot n}
    (reported : p.answer = .invariant name xs)
    (rows : sourceRows p.program xs = some ss)
    (disagree : SourceSem.agreeAt p.graph p.id.model ss = false) :
    inspect p ≠ .ok (.invariant name i slot n) :=
  fun h => Bool.eq_false_iff.mp disagree
    (SourceSem.checkReported_iff.mp (report_checked reported rows h)).2

def verify (raw : Lean.Json) : Except String Result := (decode raw).bind inspect

theorem verify_sound {raw : Lean.Json} {r : Result} (h : verify raw = .ok r) :
    ∃ p, decode raw = .ok p ∧ Established p r := by
  unfold verify at h
  cases hd : decode raw with
  | error e => rw [hd] at h; cases h
  | ok p => rw [hd] at h; exact ⟨p,rfl,inspect_sound h⟩

#print axioms verify_sound
#print axioms check
#print axioms refuse_mismatch
#print axioms refuse_disagreement
end F0029.RustSearch
