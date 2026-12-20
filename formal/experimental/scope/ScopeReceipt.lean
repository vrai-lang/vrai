import ScopeCoverage

/-!
# The source binding of a finite receipt (#581)

A finite receipt reports one outcome for one invocation. This module states what the
outcome is about, in source terms, and nothing about how it was found: the certification
mode (proof-only or engine-linked, so one never stands in for the other), the selected model,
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
  mode : Mode
  model : String
  options : List (String × String)
  invariants : List OccId
  assumptions : List OccId
  generated : List CheckId
  deadlock : DeadlockId
  slots : List Slot
  deriving Repr, DecidableEq

def Binding.ofInventory (mode : Mode) (call : Invocation) (inv : Inventory) : Binding where
  mode := mode
  model := call.model
  options := call.options
  invariants := inv.invariants.map OccId.of
  assumptions := inv.assumptions.map OccId.of
  generated := inv.generated.map CheckId.of
  deadlock := DeadlockId.of inv.deadlock
  slots := inv.slots

/-- The binding the classifier admits for an actual graph and invocation, if any. -/
def admitted (lim : Limits) (g : Graph) (call : Invocation) : Option Binding :=
  match classifyInput lim g call, modeOf call.options with
  | .inScope inv, some mode => some (Binding.ofInventory mode call inv)
  | _, _ => none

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
  · next inv _ e _ => exact classify_inScope.mp ⟨inv, e⟩
  · cases h

theorem bound_unique {lim g call b b'} (h : Bound lim g call b) (h' : Bound lim g call b') :
    b = b' := by
  unfold Bound at h h'
  rw [h] at h'
  exact Option.some.inj h'

/-- A bound receipt names the invocation's mode, model and settings, and the classifier's
inventory occurrence for occurrence, in order, duplicates included. -/
theorem bound_inventory {lim g call b} (h : Bound lim g call b) :
    ∃ inv mode, classifyInput lim g call = .inScope inv ∧ modeOf call.options = some mode ∧
      b = Binding.ofInventory mode call inv := by
  unfold Bound admitted at h
  split at h
  · next inv mode e e' => exact ⟨inv, mode, e, e', (Option.some.inj h).symm⟩
  · cases h

theorem bound_call {lim g call b} (h : Bound lim g call b) :
    b.model = call.model ∧ b.options = call.options ∧ modeOf call.options = some b.mode := by
  obtain ⟨_, _, _, e, rfl⟩ := bound_inventory h
  exact ⟨rfl, rfl, e⟩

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


/-! ## The source reading, constructor by constructor

`Reads` states the reading of each physical failure independently of `Binding.reads`.
`reads_iff` is proved by cases on `Physical`, so a branch of `Binding.reads` that is dropped,
merged or weakened breaks the proof. -/

inductive Reads (b : Binding) : Physical → SourceFailure → Prop where
  | step : Reads b .stepFault (.fault none)
  | fault {p : Nat} {s : Slot} : b.slots[p]? = some s → Reads b (.predicateFault p) (.fault (some s))
  | generated {p : Nat} : b.slots[p]? = some .generated → Reads b (.predicateFalse p) .generated
  | invariant {p i : Nat} {o : OccId} : b.slots[p]? = some (.request i) →
      b.invariants.find? (·.index = i) = some o → Reads b (.predicateFalse p) (.invariant o)
  | deadlock : b.deadlock.enabled = true → Reads b .deadlock .deadlock

theorem reads_iff (b : Binding) (f : Physical) (why : SourceFailure) :
    b.reads f = some why ↔ Reads b f why := by
  cases f with
  | stepFault =>
    simp only [Binding.reads, Option.some.injEq]
    constructor
    · rintro rfl; exact .step
    · rintro ⟨⟩; rfl
  | predicateFault p =>
    simp only [Binding.reads, Option.map_eq_some_iff]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact .fault hs
    · intro r; cases r; exact ⟨_, by assumption, rfl⟩
  | predicateFalse p =>
    simp only [Binding.reads]
    constructor
    · intro h
      split at h
      · next hs => cases h; exact .generated hs
      · next i hs =>
        obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.mp h
        exact .invariant hs ho
      · cases h
    · intro r
      cases r with
      | generated => simp [*]
      | invariant => simp [*]
  | deadlock =>
    simp only [Binding.reads]
    constructor
    · intro h
      split at h
      · next he => cases h; exact .deadlock he
      · cases h
    · intro r; cases r; simp [*]

/-! ## The deadlock policy, as the source writes it

`deadlockSetting` reads the first `deadlock` setting of a model by entry position as a
Boolean literal, the default when there is none, and nothing for any other value. It reads
only the written entries, so the independent semantics can prove the same of its frame;
together the two lemmas say that `Binding.reads .deadlock` and the semantics' deadlock test
consult the same policy. -/

def deadlockIn : List (Nat × ModelEntry) → Option DeadlockId
  | [] => some .absent
  | (j, .set k v _) :: rest =>
    if k.text = "deadlock" then
      match v with
      | .mk (.bool b) vs => some (.explicit j b vs.lo vs.hi)
      | _ => none
    else deadlockIn rest
  | _ :: rest => deadlockIn rest

def deadlockSetting (es : List ModelEntry) : Option DeadlockId := deadlockIn (indexed 0 es)

def pickDeadlock : EntryOcc → Option DeadlockPolicy
  | .deadlock j _ b vs _ => some (.explicit j b vs)
  | _ => none

theorem inventory_deadlock (inv : Inventory) :
    inv.deadlock = (inv.entries.findSome? pickDeadlock).getD .absent := by
  unfold Inventory.deadlock pickDeadlock
  rfl

theorem pick_setEntry {j : Nat} {k : Ident} {v : Expr} {s : Span} (hk : ¬ k.text = "deadlock") :
    pickDeadlock (setEntry j k v s) = none := by
  unfold setEntry
  split
  · rfl
  · rfl
  · split
    · next h => exact absurd h hk
    · rfl
  · rfl

theorem deadlockIn_inventory :
    ∀ (L : List (Nat × ModelEntry)),
      (∀ p ∈ L, ∀ k v s, p.2 = .set k v s → k.text = "deadlock" → ∃ b vs, v = .mk (.bool b) vs) →
      deadlockIn L = some (DeadlockId.of (((L.map inventoryEntry).findSome? pickDeadlock).getD .absent))
  | [], _ => rfl
  | (j, e) :: rest, h => by
    have ih := deadlockIn_inventory rest fun p m => h p (List.mem_cons_of_mem _ m)
    cases e with
    | set k v s =>
      by_cases hk : k.text = "deadlock"
      · obtain ⟨b, vs, rfl⟩ := h (j, .set k v s) (List.mem_cons_self ..) k v s rfl hk
        have hr : requestList k = none := by simp [requestList, hk]
        simp [deadlockIn, hk, inventoryEntry, setEntry, hr, pickDeadlock, DeadlockId.of, List.findSome?_cons]
      · simp only [deadlockIn, hk, ite_false, List.map_cons, List.findSome?_cons, inventoryEntry,
          pick_setEntry hk]
        exact ih
    | _ => simpa [deadlockIn, inventoryEntry, pickDeadlock, List.findSome?_cons] using ih

/-- Under `Bound`, the receipt's deadlock policy is the selected model's written setting. -/
theorem bound_deadlock {lim g call b} (h : Bound lim g call b) :
    ∃ m, modelsNamed (entryItems g) call.model = [m] ∧ deadlockSetting m.entries = some b.deadlock := by
  have adm := bound_inScope h
  obtain ⟨inv, mode, e, _, rfl⟩ := bound_inventory h
  unfold classifyInput at e
  split at e
  · cases e
  · dsimp only at e
    generalize hm : modelsNamed ((g.files.head?.map (·.ast.items)).getD []) call.model = ms at e
    match ms, e with
    | [], e => cases e
    | _ :: _ :: _, e => cases e
    | [m], e =>
      cases e
      refine ⟨m, hm, ?_⟩
      simp only [Binding.ofInventory, deadlockSetting, inventory_deadlock, inventory]
      apply deadlockIn_inventory
      intro p hp k v s hpe hk
      have hmem : p.2 ∈ m.entries := by
        rw [← indexed_snd 0 m.entries]; exact List.mem_map_of_mem hp
      rw [hpe] at hmem
      obtain ⟨_, _, _, ht⟩ := covered_entries adm hm hmem
      rcases entry_value ht with ⟨h1 | h1, _⟩ | ⟨_, hb⟩ | h1 | h1
      all_goals first | exact hb | (rw [hk] at h1; contradiction)

end Scope
