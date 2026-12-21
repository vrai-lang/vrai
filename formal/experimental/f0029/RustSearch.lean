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

namespace Blocked

def translated (M : Model) (tr : List TypedTLA.Val) : Bool :=
  M.plain && Witness.clean M tr && tr.tail.all (fun s => !badAt M s) &&
    tr.head?.any (fun s => M.invs.all (fun f => isTrue (M.ev (Model.env s) f))) &&
    replayDead M tr

theorem translated_sound {M tr} (h : translated M tr = true) : ¬ SafeC M := by
  simp only [translated, Bool.and_eq_true] at h
  intro safe
  exact replay_refutes (tr := tr) (.inr (.inr h.2)) ((safeC_iff_safe h.1.1.1.1).mp safe)

end Blocked

inductive Result where
  | closure (entries : Nat)
  | deadlock (traceStates : Nat)
  | invariant (name : String) (occurrence slot traceStates : Nat)
  deriving DecidableEq, Repr

/-- Structurally recursive specification for the kernel. The standard
    well-founded sort does not reduce on quoted covers. -/
private def mergeRows (le : TypedTLA.Val → TypedTLA.Val → Bool) :
    Nat → List TypedTLA.Val → List TypedTLA.Val → List TypedTLA.Val
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | n+1, x :: xs, y :: ys =>
    if le x y then x :: mergeRows le n xs (y :: ys)
    else y :: mergeRows le n (x :: xs) ys

private theorem mergeRows_eq (le) (n) (xs ys : List TypedTLA.Val)
    (bound : xs.length + ys.length ≤ n) :
    mergeRows le n xs ys = xs.merge ys le := by
  induction n generalizing xs ys with
  | zero =>
    simp at bound
    simp [mergeRows, bound.1, bound.2]
  | succ n ih =>
    cases xs <;> cases ys <;> simp [mergeRows]
    rw [List.merge]
    simp only [List.length_cons] at bound
    split <;> rw [ih _ _ (by simp only [List.length_cons]; omega)]

private def sortRows (le : TypedTLA.Val → TypedTLA.Val → Bool) :
    Nat → List TypedTLA.Val → List TypedTLA.Val
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, xs =>
    let cut := (xs.length + 1) / 2
    mergeRows le xs.length (sortRows le n (xs.take cut)) (sortRows le n (xs.drop cut))

private theorem sortRows_eq (le) (n) (xs : List TypedTLA.Val) (bound : xs.length ≤ n) :
    sortRows le n xs = xs.mergeSort le := by
  induction n generalizing xs with
  | zero => simp at bound; simp [sortRows, bound]
  | succ n ih =>
    match xs with
    | [] => simp [sortRows]
    | [x] => simp [sortRows]
    | x :: y :: zs =>
      let data := x :: y :: zs
      let cut := (data.length + 1) / 2
      have len : 2 ≤ data.length := by simp [data]
      change data.length ≤ n + 1 at bound
      have left : (data.take cut).length ≤ n := by rw [List.length_take]; unfold cut; omega
      have right : (data.drop cut).length ≤ n := by rw [List.length_drop]; unfold cut; omega
      change mergeRows le data.length (sortRows le n (data.take cut))
        (sortRows le n (data.drop cut)) = data.mergeSort le
      rw [ih _ left, ih _ right, mergeRows_eq, ← List.mergeSort_append, List.take_append_drop]
      all_goals
        simp only [List.length_mergeSort, List.length_take, List.length_drop]
        unfold cut
        omega

/-- Only the lookup index is sorted. Keep the original efficient sort at runtime. -/
def ordered (xs : List TypedTLA.Val) :=
  sortRows (fun a b => a.cmp b != .gt) xs.length xs

private def fastOrder (xs : List TypedTLA.Val) :=
  xs.mergeSort (fun a b => a.cmp b != .gt)

@[csimp] private theorem ordered_eq : @ordered = @fastOrder := by
  funext xs
  exact sortRows_eq _ xs.length xs (Nat.le_refl _)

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

/-- Unconditional row facts. They establish safety or a replay in the
    independent source semantics even before production acceptance. -/
inductive RowEvidence (p : Packet) {M : Model} (a : Inputs p M) : Answer → Result → Prop
  | closure {xs : List SpockIR.Val} {ss : List SourceSem.Val} {tree : VTree} :
    xs ≠ [] → xs.Nodup → xs.length = p.distinct →
    CertifiedRun.CoverOK a.ir xs → (∀ x, Lowering.IRReach a.ir x → x ∈ xs) →
    Lowering.IRSafe a.ir → SafeC M →
    SameRows p.program xs (coreRows p.program xs) ss →
    tree.toList.Perm (coreRows p.program xs) →
    Finite.Certified a.core (.closure tree) →
    SourceSem.checkSafe p.graph p.id.model ss = true →
    SourceSem.Safe p.graph p.id.model →
    RowEvidence p a (.closure xs) (.closure xs.length)
  | invariant {xs : List SpockIR.Val} {ss : List SourceSem.Val}
      {i slot : Nat} {name owner member : String} {occ : _root_.Scope.OccId} :
    name = owner ++ "::" ++ member →
    p.requests[i]?.map Request.name = some name →
    a.binding.invariants[i]? = some occ → occ.index = i →
    a.binding.reads (.predicateFalse slot) = some (.invariant occ) →
    Replay a.ir i xs → (¬ Lowering.IRSafe a.ir) →
    SameRows p.program xs (coreRows p.program xs) ss →
    NamedFailure M (traceOf p xs) slot →
    Finite.Certified a.core (.failure (.invariant i slot owner member) (traceOf p xs)) →
    SourceSem.namesSlot p.graph p.id.model (.predicateFalse slot) (.request i) = true →
    sourceRows p.program xs = some ss →
    SourceSem.checkReported p.graph p.id.model ss (.predicateFalse slot) = true →
    SourceSem.Replay p.graph p.id.model ss (.predicateFalse slot) →
    SourceSem.EngineNames p.graph p.id.model ss (.predicateFalse slot) →
    RowEvidence p a (.invariant name xs) (.invariant name i slot xs.length)
  | deadlock {xs : List SpockIR.Val} {ss : List SourceSem.Val} :
    a.binding.reads .deadlock = some .deadlock →
    Blocked.Replay a.ir xs → (¬ Lowering.IRSafe a.ir) →
    SameRows p.program xs (coreRows p.program xs) ss →
    Blocked.translated M (traceOf p xs) = true → (¬ SafeC M) →
    Finite.Certified a.core (.failure .deadlock (traceOf p xs)) →
    sourceRows p.program xs = some ss →
    SourceSem.checkReported p.graph p.id.model ss .deadlock = true →
    SourceSem.Replay p.graph p.id.model ss .deadlock →
    SourceSem.EngineNames p.graph p.id.model ss .deadlock →
    RowEvidence p a (.deadlock xs) (.deadlock xs.length)

def validateRows (p : Packet) {M : Model} (a : Inputs p M) :
    (answer : Answer) → Except String {r : Result // RowEvidence p a answer r}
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
      rw [exactTree, ordered_eq]
      exact List.mergeSort_perm data _
    return ⟨.closure xs.length,.closure shape.1 shape.2.1 shape.2.2 direct ir.1 ir.2
      (Lowering.checkLowering_sound a.lowered ir.2) (sameRows mapped) perm
      (Finite.certify a.core (.closure tree) a.ready ok) source (SourceSem.closure_safe source)⟩
  | .deadlock xs => do
    let ⟨read⟩ ← requireFact "deadlock is disabled" (a.binding.reads .deadlock = some .deadlock)
    let ⟨raw⟩ ← requireFact "IR deadlock replay" (Blocked.dead a.ir xs = true)
    let ⟨ss,mapped⟩ ← checkedSome "unsupported state representation" (sourceRows p.program xs)
    let tr := traceOf p xs
    let ⟨blocked⟩ ← requireFact "translated deadlock" (Blocked.translated M tr = true)
    let candidate := Finite.Candidate.failure .deadlock tr
    let ⟨ok⟩ ← requireFact "F0029 deadlock" (Finite.accepts a.core candidate = true)
    let ⟨source⟩ ← requireFact "source deadlock or engine diagnosis mismatch"
      (SourceSem.checkReported p.graph p.id.model ss .deadlock = true)
    have ir := Blocked.replay_ok raw
    have report := SourceSem.checkReported_sound source
    return ⟨.deadlock xs.length, .deadlock read ir.1 ir.2 (sameRows mapped) blocked
      (Blocked.translated_sound blocked) (Finite.certify a.core candidate a.ready ok)
      mapped source report.1 report.2⟩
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
      (Witness.replayNamedInvC M tr slot = true)
    let candidate := Finite.Candidate.failure (.invariant i slot owner member) tr
    let ⟨ok⟩ ← requireFact "F0029 replay" (Finite.accepts a.core candidate = true)
    let ⟨names⟩ ← requireFact "source slot mismatch"
      (SourceSem.namesSlot p.graph p.id.model (.predicateFalse slot) (.request i) = true)
    let ⟨source⟩ ← requireFact "source replay or engine diagnosis mismatch"
      (SourceSem.checkReported p.graph p.id.model ss (.predicateFalse slot) = true)
    have ir := replay_ok raw
    have report := SourceSem.checkReported_sound source
    return ⟨.invariant name i slot xs.length,
      .invariant (owner := owner) (member := member) identity.1 identity.2 atIndex read.1
        read.2 ir.1 ir.2 (sameRows mapped) (Witness.replayNamedInvC_sound named)
        (Finite.certify a.core candidate a.ready ok) names mapped source report.1 report.2⟩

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
