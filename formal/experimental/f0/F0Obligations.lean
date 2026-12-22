import F0Fragment
import F0Induction

namespace F0
open SourceSem

def Test.holds (x : Int) : Test → Prop
  | .lower n => x ≥ n
  | .upper n => x ≤ n
  | .omit n => x ≠ n

def invariant (x : Int) : List Test → Prop
  | [] => True
  | t :: ts => t.holds x ∧ invariant x ts

def Test.observe (x : Int) (t : Test) : Pred :=
  predOf (.ok (.bool (match t with
    | .lower n => decide (x ≥ n)
    | .upper n => decide (x ≤ n)
    | .omit n => decide (Val.int x ≠ Val.int n))))

def Write.value (x : Int) : Write → Int
  | .put n => n
  | .inc n _ => x + n

def defined (z : Int) := minI64 ≤ z ∧ z ≤ maxI64

-- Keep the checked RHS inside the source record constructor. This lets the
-- kernel compare open terms before we know whether addition succeeds.
def emit (c : Ctx) (s : Surface.Span) (v : Res Val) : Run :=
  Run.ofRes do
    let st := c.frame.state
    let written ← mapM' (fun (_ : Unit) => do pure ("x", ← v)) [()]
    let vs ← assemble c st.fields written none s
    pure (.record st.name.text (st.fields.map (·.name.text)) (.ofList vs))

def Write.run (c : Ctx) (x : Int) : Write → Run
  | .put n => .done [row n] false
  | .inc n s => emit c s (add x n)

def Write.stores (c : Ctx) : Write → Prop
  | .put _ => True
  | .inc _ s => ∀ z, emit c s (.ok (.int z)) = .done [row z] false

def Program.run (p : Program) (c : Ctx) (x : Int) : Run :=
  match boolOf (.ok (.bool (decide (Val.int x = Val.int p.pivot)))) with
  | .ok true => p.yes.run c x
  | .ok false => p.no.run c x
  | .fault => .done [] true
  | .gap g => .gap g

structure Dynamics (c : Ctx) (starts : List Val) (p : Program) : Prop where
  init : starts = [row p.start]
  stepEq : ∀ x, step c (row x) = p.run c x
  yes : p.yes.stores c
  no : p.no.stores c

structure Corresponds (c : Ctx) (starts : List Val) (p : Program) : Prop
    extends Dynamics c starts p where
  slots : ∀ x, preds c (row x) = p.tests.map (Test.observe x)

-- A fault emits no successor. Its separate definedness goal remains mandatory.
def Preserves (p : Program) (guard : Int → Prop) (w : Write) :=
  ∀ x, invariant x p.tests → guard x → defined (w.value x) → invariant (w.value x) p.tests

def DefinedOn (p : Program) (guard : Int → Prop) (w : Write) :=
  ∀ x, invariant x p.tests → guard x → defined (w.value x)

structure Obligations (p : Program) : Prop where
  initial : invariant p.start p.tests
  yesDefined : DefinedOn p (· = p.pivot) p.yes
  noDefined : DefinedOn p (· ≠ p.pivot) p.no
  yesPreserved : Preserves p (· = p.pivot) p.yes
  noPreserved : Preserves p (· ≠ p.pivot) p.no

private theorem stored {w : Write} {c : Ctx} {x : Int}
    (h : w.stores c) (ok : defined (w.value x)) :
    w.run c x = .done [row (w.value x)] false := by
  cases w with
  | put => rfl
  | inc n s =>
    have range : inRange (x + n) = true := by
      simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]
      exact ok
    simp only [Write.run, add, checked, range, ite_true]
    exact h _

theorem transition {c starts p} (d : Dynamics c starts p) (o : Obligations p)
    {x} (hx : invariant x p.tests) :
    ∃ y, step c (row x) = .done [row y] false ∧ invariant y p.tests := by
  rw [d.stepEq, Program.run]
  by_cases h : x = p.pivot
  · rw [decide_eq_true (congrArg Val.int h)]
    exact ⟨_, stored d.yes (o.yesDefined x hx h), o.yesPreserved x hx h (o.yesDefined x hx h)⟩
  · simp only [Val.int.injEq, h, decide_false, boolOf]
    exact ⟨_, stored d.no (o.noDefined x hx h), o.noPreserved x hx h (o.noDefined x hx h)⟩

private theorem cleanSlots {x ts} (h : invariant x ts) :
    ts.map (Test.observe x) = List.replicate ts.length (.verdict .holds) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨ht,rest⟩ := h
    rw [List.map_cons, ih rest, List.length_cons, List.replicate_succ]
    cases t <;> simp only [Test.holds] at ht <;>
      simp [Test.observe, ht, predOf]

private theorem cleanList (n i : Nat) :
    let ps : List Pred := List.replicate n (.verdict .holds)
    ps.find? isGap = none ∧ firstIndex (· == .verdict .faults) i ps = none ∧
      firstIndex (· == .verdict .fails) i ps = none := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ]
    exact ih (i+1)

theorem establish {g c starts p} (ready : load g "probe" = .ready c starts)
    (d : Corresponds c starts p) (o : Obligations p) : Safe g "probe" := by
  apply safe ready (fun v => ∃ x, v = row x ∧ invariant x p.tests)
  · intro v hv
    exact ⟨_, List.mem_singleton.mp (d.init ▸ hv : v ∈ [row p.start]), o.initial⟩
  · rintro _ ⟨x,rfl,hx⟩ w hw
    obtain ⟨y,eq,hy⟩ := transition d.toDynamics o hx
    simp only [Follows, successors, eq, dedup, List.filter_nil, List.mem_singleton] at hw
    exact ⟨_,hw,hy⟩
  · rintro _ ⟨x,rfl,hx⟩
    obtain ⟨y,eq,_⟩ := transition d.toDynamics o hx
    obtain ⟨gap,fault,bad⟩ := cleanList p.tests.length 0
    simp [diagnose, eq, d.slots, cleanSlots hx, gap, fault, bad]

end F0
