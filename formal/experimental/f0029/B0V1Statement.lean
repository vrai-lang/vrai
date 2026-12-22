import B0Admission
import SemOutcome

/-! Proposed source reading for B0 receipts. The arguments are public data.
    No resolver result, produced model or successful verifier is a premise. -/
namespace F0029.B0.V1
open Surface SourceSem

def contract : String := "vrai.b0-source/1"
def limits : Scope.Limits := ⟨127⟩

/-- Declaration identity and written occurrence identity are separate.
    The latter also lives in the exact source binding. -/
structure RequestSite where
  name : String
  occurrence : Nat
  position : Nat
  file : String
  lo : Nat
  hi : Nat
  deriving DecidableEq

def site (entry : String) (o : Occurrence) : RequestSite :=
  ⟨o.written.owner.text ++ "::" ++ o.declaration.name.text,
    o.index,o.index,entry,o.declaration.site.lo,o.declaration.site.hi⟩

def written (o : Occurrence) : Scope.OccId :=
  ⟨.invariants,o.entry,o.index,[o.written.owner.text,o.written.member.text],
    o.written.expr.lo,o.written.expr.hi⟩

def Layout (entry : String) (q : Reading) (requests : List RequestSite)
    (b : Scope.Binding) : Prop :=
  requests = (inventory q.program).map (site entry) ∧
  b.invariants = (inventory q.program).map written ∧
  b.slots = (inventory q.program).map (fun o => Scope.Slot.request o.index) ∧
  b.generated = [] ∧ b.assumptions = [] ∧ b.deadlock.enabled = false

inductive Summary where
  | closure (entries : Nat)
  | invariant (name : String) (occurrence slot traceStates : Nat)
  deriving DecidableEq, Repr

/-- A closure contains exactly the reported rows. Replay starts at the
    initial state and identifies only the reported false occurrence. -/
def Verdict (g : Graph) (call : Scope.Invocation) (requests : List RequestSite)
    (b : Scope.Binding) : Summary → Scope.Claim Val → Prop
  | .closure n, .closure rows =>
    rows.length = n ∧ rows ≠ [] ∧
    (∃ ctx starts, load g call.model = .ready ctx starts ∧ Closure ctx starts rows) ∧
    Domain.FiniteClaim limits g call.model call.options
  | .invariant name i slot n, .failure (.predicateFalse j) (.invariant occ) rows =>
    rows.length = n ∧ i = slot ∧ slot = j ∧ occ.index = i ∧
    requests[i]?.map RequestSite.name = some name ∧
    b.invariants[i]? = some occ ∧ b.reads (.predicateFalse slot) = some (.invariant occ) ∧
    Outcome.FiniteViolation limits g call.model call.options rows (.predicateFalse slot) ∧
    EngineNames g call.model rows (.predicateFalse slot) ∧ ¬ Safe g call.model
  | _, _ => False

structure Certifies (tag : String) (g : Graph) (call : Scope.Invocation)
    (requests : List RequestSite) (result : Summary) (s : Scope.Receipt Val) : Prop where
  version : tag = contract
  checker : ∃ st, Check.checkModel g call.model false = .ok st
  selected : ∃ q, SpecB0 g call.model q ∧ Within installed q ∧
    Layout g.entry q requests s.binding
  bound : Scope.Bound limits g call s.binding
  engine : s.binding.mode = .engineLinked
  accepted : s.accepts limits g call (Outcome.evidence g call.model s.binding) = true
  verdict : Verdict g call requests s.binding result s.claim

/-- Independent agreement is observable even for a cover whose predicates
    are all true. It includes the complete slot sequence and deadlock policy. -/
theorem Certifies.agrees {tag g call requests result s}
    (h : Certifies tag g call requests result s) :
    Outcome.Agrees g call.model s.binding := by
  obtain ⟨_,plain⟩ := h.checker
  have sound := Outcome.receipt_sound plain h.accepted
  cases hc : s.claim with
  | closure rows => exact (sound.1 rows hc).2
  | failure f why tr => exact (sound.2 f why tr hc).2.1

theorem Certifies.source {tag g call requests result s}
    (h : Certifies tag g call requests result s) :
    match (generalizing := false) result with
    | .closure _ => Safe g call.model
    | .invariant .. => ¬ Safe g call.model := by
  have v := h.verdict
  unfold Verdict at v
  split at v
  · exact v.2.2.2.safe
  · obtain ⟨_,_,_,_,_,_,_,_,_,bad⟩ := v
    exact bad
  · contradiction

end F0029.B0.V1
