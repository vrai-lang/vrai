import RustSearchLinks
import RustSearchValidation

/- One search, checked at the executed IR, the production translation,
   the F0029 model and the independent source semantics. No oracle for
   a second set of states or for which request should have failed. -/
namespace F0029.RustSearch
open Pipeline
open SourceSem.Outcome (FiniteViolation agrees source_closure source_reported)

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
  | deadlock {xs : List SpockIR.Val} {ss : List SourceSem.Val} :
    a.binding.reads .deadlock = some .deadlock →
    Blocked.Replay a.ir xs → (¬ Lowering.IRSafe a.ir) →
    SameRows p.program xs (coreRows p.program xs) ss →
    Blocked.translated a.translation.model.M (traceOf p xs) = true → (¬ SafeC a.translation.model.M) →
    Finite.Certified a.core (.failure .deadlock (traceOf p xs)) →
    sourceRows p.program xs = some ss →
    SourceSem.checkReported p.graph p.id.model ss .deadlock = true →
    FiniteViolation limits p.graph p.id.model p.options ss .deadlock →
    SourceSem.EngineNames p.graph p.id.model ss .deadlock →
    SourceSem.Outcome.Agrees p.graph p.id.model a.binding →
    Evidence p a (.deadlock xs) (.deadlock xs.length)

theorem attach {p : Packet} (a : Links p) (agree : agrees p.graph p.id.model a.binding = true)
    {answer : Answer} {r : Result} (h : RowEvidence p a.inputs answer r) : Evidence p a answer r := by
  cases h with
  | closure ne nd count direct reach ir safe rows perm core source _ =>
    have claim := source_closure (call := p.call) a.plainOK a.bound agree source
    exact .closure ne nd count direct reach ir safe rows perm core source claim.1 claim.2
  | deadlock read raw ir rows blocked unsafeModel core mapped source _ _ =>
    obtain ⟨bad,engine,bindings,resolution⟩ := source_reported (call := p.call)
      (f := .deadlock) (why := .deadlock) a.plainOK a.bound agree read source
    exact .deadlock resolution raw ir rows blocked unsafeModel core mapped source bad engine bindings
  | @invariant xs ss i slot name owner member occ id req atIndex idx read raw ir rows
        named core names mapped source _ _ =>
    obtain ⟨bad,engine,bindings,resolution⟩ := source_reported (call := p.call)
      (f := .predicateFalse slot) (why := .invariant occ) a.plainOK a.bound agree read source
    exact .invariant (owner := owner) (member := member) id req atIndex idx resolution
      raw ir rows named core names mapped source bad engine bindings

def validate (p : Packet) (a : Links p) (agree : agrees p.graph p.id.model a.binding = true)
    (answer : Answer) : Except String {r : Result // Evidence p a answer r} := do
  let ⟨r,h⟩ ← validateRows p a.inputs answer
  return ⟨r,attach a agree h⟩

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
