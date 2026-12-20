import ScopeClassify

/-!
# The source binding of a finite receipt (#581)

A finite receipt reports one outcome for one invocation. This module states what the
outcome is about, in source terms, and nothing about how it was found: the selected model,
the settings exactly as written on the command line, every invariant and assumption
occurrence in order with duplicates, the generated checks, the deadlock policy, and the
physical slots. It reads no resolver or translator output.

`Bound lim g call b` holds when `b` is the binding the classifier admitted for the actual
graph `g` and invocation `call`. It is decidable, so a verifier recomputes it rather than
trusting the receipt. The graph is the verifier's own parse of the input bytes, so a receipt
never supplies it.

The source verdict theorems of the independent semantics consume this module. They take a
`Bound` premise and a `Physical` failure in the semantics' own slot numbering, and read the
source outcome through `Binding.reads`:

* closure: `Bound lim g call b → <closure check accepts> → Safe g call.model`
* violation: `Bound lim g call b → b.reads f = some why → <replay accepts tr f> →
  Violation g call.model tr f`

`Receipt.accepts` is the combined decision: the binding, the source reading of the reported
failure, and the semantics' check of the evidence, which the semantics supplies.
-/

namespace Scope
open Surface

/-- A request occurrence by source identity: list, zero-based index, entry position,
written path and span. Two equal requests in one list differ in index and span. -/
structure OccId where
  list : RequestList
  entry : Nat
  index : Nat
  key : List String
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

def OccId.of (o : RequestOcc) : OccId := ⟨o.list, o.entry, o.index, o.key, o.span.lo, o.span.hi⟩

/-- A generated range check by source identity. -/
structure CheckId where
  field : Nat
  name : String
  site : Nat
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

def CheckId.of (c : GeneratedOcc) : CheckId := ⟨c.field, c.name.text, c.site, c.span.lo, c.span.hi⟩

/-- The deadlock policy by source identity: the absent default, or the written entry. -/
inductive DeadlockId where
  | absent
  | explicit (entry : Nat) (value : Bool) (lo hi : Nat)
  deriving Repr, DecidableEq

def DeadlockId.of : DeadlockPolicy → DeadlockId
  | .absent => .absent
  | .explicit e v s => .explicit e v s.lo s.hi

def DeadlockId.enabled : DeadlockId → Bool
  | .absent => true
  | .explicit _ b _ _ => b

/-- Everything a finite outcome is about, in source order. -/
structure Binding where
  model : String
  options : List (String × String)
  invariants : List OccId
  assumptions : List OccId
  generated : List CheckId
  deadlock : DeadlockId
  slots : List Slot
  deriving Repr, DecidableEq

def Binding.ofInventory (call : Invocation) (inv : Inventory) : Binding where
  model := call.model
  options := call.options
  invariants := inv.invariants.map OccId.of
  assumptions := inv.assumptions.map OccId.of
  generated := inv.generated.map CheckId.of
  deadlock := DeadlockId.of inv.deadlock
  slots := inv.slots

/-- The binding the classifier admits for an actual graph and invocation, if any. -/
def admitted (lim : Limits) (g : Graph) (call : Invocation) : Option Binding :=
  match classifyInput lim g call with
  | .inScope inv => some (Binding.ofInventory call inv)
  | .refused _ => none

/-- A receipt's binding is the one the classifier admitted for this graph and invocation. -/
def Bound (lim : Limits) (g : Graph) (call : Invocation) (b : Binding) : Prop :=
  admitted lim g call = some b

instance (lim : Limits) (g : Graph) (call : Invocation) (b : Binding) :
    Decidable (Bound lim g call b) :=
  inferInstanceAs (Decidable (admitted lim g call = some b))

/-- A first mandatory failure in physical slot numbering, as the semantics reports it. -/
inductive Physical where
  | stepFault
  | predicateFault (slot : Nat)
  | predicateFalse (slot : Nat)
  | deadlock
  deriving Repr, DecidableEq

/-- A first mandatory failure in source terms. A fault names its physical slot, or none for
a step fault, since a faulting slot need not be false. -/
inductive SourceFailure where
  | invariant (occ : OccId)
  | generated
  | fault (slot : Option Slot)
  | deadlock
  deriving Repr, DecidableEq

/-- The source reading of a physical failure. A false slot names the generated checks or
one invariant occurrence by index. A deadlock reads only when the policy enables it. -/
def Binding.reads (b : Binding) : Physical → Option SourceFailure
  | .stepFault => some (.fault none)
  | .predicateFault p => (b.slots[p]?).map fun s => .fault (some s)
  | .predicateFalse p => match b.slots[p]? with
    | some .generated => some .generated
    | some (.request i) => (b.invariants.find? (·.index = i)).map .invariant
    | none => none
  | .deadlock => if b.deadlock.enabled then some .deadlock else none

/-- What a receipt claims: a closure over some states, or a first failure on a trace,
reported both physically and in source terms. The state type is the semantics'. -/
inductive Claim (σ : Type) where
  | closure (states : List σ)
  | failure (physical : Physical) (why : SourceFailure) (trace : List σ)

structure Receipt (σ : Type) where
  binding : Binding
  claim : Claim σ

/-- The combined decision. `evidence` is the semantics' check of the states or trace
against `g`; this module only requires that it is consulted. -/
def Receipt.accepts {σ : Type} (lim : Limits) (g : Graph) (call : Invocation)
    (evidence : Claim σ → Bool) (r : Receipt σ) : Bool :=
  decide (Bound lim g call r.binding) &&
  (match r.claim with
   | .closure _ => true
   | .failure f why _ => decide (r.binding.reads f = some why)) &&
  evidence r.claim

theorem bound_inScope {lim g call b} (h : Bound lim g call b) : InScope lim g call := by
  unfold Bound admitted at h
  split at h
  · next inv e => exact classify_inScope.mp ⟨inv, e⟩
  · cases h

theorem bound_unique {lim g call b b'} (h : Bound lim g call b) (h' : Bound lim g call b') :
    b = b' := by
  unfold Bound at h h'
  rw [h] at h'
  exact Option.some.inj h'

/-- A bound receipt names the invocation's model and settings, and the classifier's
inventory occurrence for occurrence, in order, duplicates included. -/
theorem bound_inventory {lim g call b} (h : Bound lim g call b) :
    ∃ inv, classifyInput lim g call = .inScope inv ∧ b = Binding.ofInventory call inv := by
  unfold Bound admitted at h
  split at h
  · next inv e => exact ⟨inv, e, (Option.some.inj h).symm⟩
  · cases h

theorem bound_call {lim g call b} (h : Bound lim g call b) :
    b.model = call.model ∧ b.options = call.options := by
  obtain ⟨_, _, rfl⟩ := bound_inventory h
  exact ⟨rfl, rfl⟩

/-- Out of scope means no binding: a refused input has no receipt. -/
theorem refused_unbound {lim g call r b} (h : SourceFirst lim g call r) : ¬ Bound lim g call b := by
  intro hb
  exact scope_disjoint (bound_inScope hb) h

theorem accepts_sound {σ : Type} {lim g call} {evidence : Claim σ → Bool} {r : Receipt σ}
    (h : r.accepts lim g call evidence = true) :
    Bound lim g call r.binding ∧ evidence r.claim = true ∧
    ∀ f why tr, r.claim = .failure f why tr → r.binding.reads f = some why := by
  unfold Receipt.accepts at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb, hr⟩, he⟩ := h
  refine ⟨hb, he, fun f why tr e => ?_⟩
  rw [e] at hr
  simpa using hr

end Scope
