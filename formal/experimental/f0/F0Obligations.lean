import F0Fragment
import F0Induction

namespace F0
open SourceSem

def Test.holds (x : Int) : Test → Prop
  | .lower n => x ≥ n
  | .upper n => x ≤ n
  | .omit n => x ≠ n
  | .bounds a b => a ≤ x ∧ x ≤ b

def invariant (x : Int) : List Test → Prop
  | [] => True
  | t :: ts => t.holds x ∧ invariant x ts

def Test.observe (x : Int) : Test → Pred
  | .lower n => predOf (.ok (.bool (decide (x ≥ n))))
  | .upper n => predOf (.ok (.bool (decide (x ≤ n))))
  | .omit n => predOf (.ok (.bool (decide (Val.int x ≠ Val.int n))))
  | .bounds a b =>
    .verdict (if [decide (a ≤ x) && decide (x ≤ b)].all id then .holds else .fails)

def Write.value (x : Int) : Write → Int
  | .put n => n
  | .inc n _ => x + n
  | .wrap n k _ => (x + n) % k

def defined (z : Int) := minI64 ≤ z ∧ z ≤ maxI64

-- Keep the checked RHS inside the source record constructor. This lets the
-- kernel compare open terms before we know whether addition succeeds.
def emit (c : Ctx) (s : Surface.Span) (v : Res Val) : Run :=
  Run.ofRes do
    let st := c.frame.state
    let written ← mapM' (fun (_ : Unit) => do pure ("x", ← v)) [()]
    let vs ← assemble c st.fields written none s
    pure (.record st.name.text (st.fields.map (·.name.text)) (.ofList vs))

-- The remainder bridge uses Euclidean mod only for nonnegative dividends.
def Write.valid (x : Int) (w : Write) :=
  defined (w.value x) ∧ match w with
    | .wrap n k _ => defined (x + n) ∧ 0 ≤ x + n ∧ 0 < k
    | _ => True

def Write.run (c : Ctx) (x : Int) : Write → Run
  | .put n => .done [row n] false
  | .inc n s => emit c s (add x n)
  | .wrap n k s => emit c s (do
      let a ← intOf (← add x n)
      rem a k)

def Write.stores (c : Ctx) : Write → Prop
  | .put _ => True
  | .inc _ s | .wrap _ _ s => ∀ z, emit c s (.ok (.int z)) = .done [row z] false

def Action.select (x : Int) : Action → Write
  | .single w => w
  | .branch pivot yes no => if x = pivot then yes else no

def Action.run (c : Ctx) (x : Int) : Action → Run
  | .single w => w.run c x
  | .branch pivot yes no =>
    match boolOf (.ok (.bool (decide (Val.int x = Val.int pivot)))) with
    | .ok true => yes.run c x
    | .ok false => no.run c x
    | .fault => .done [] true
    | .gap g => .gap g

def Action.stores (c : Ctx) : Action → Prop
  | .single w => w.stores c
  | .branch _ yes no => yes.stores c ∧ no.stores c

structure Dynamics (c : Ctx) (starts : List Val) (p : Program) : Prop where
  init : starts = [row p.start]
  stepEq : ∀ x, step c (row x) = p.action.run c x
  stores : p.action.stores c

structure Corresponds (c : Ctx) (starts : List Val) (p : Program) : Prop
    extends Dynamics c starts p where
  slots : ∀ x, preds c (row x) = p.requested.map (Test.observe x)

-- Preservation applies only to defined results. Definedness is mandatory.
structure Closed (p : Program) : Prop where
  initial : invariant p.start p.candidate
  arithmetic : ∀ x, invariant x p.candidate → (p.action.select x).valid x
  preserve : ∀ x, invariant x p.candidate → (p.action.select x).valid x →
    invariant ((p.action.select x).value x) p.candidate

structure Obligations (p : Program) : Prop extends Closed p where
  implies : ∀ x, invariant x p.candidate → invariant x p.requested

private theorem checked_ok {x} (h : defined x) : checked x = .ok (.int x) := by
  have range : inRange x = true := by
    simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]
    exact h
  simp [checked, range]

private theorem stored {w : Write} {c : Ctx} {x : Int}
    (h : w.stores c) (ok : w.valid x) :
    w.run c x = .done [row (w.value x)] false := by
  cases w with
  | put => rfl
  | inc n s =>
    simp only [Write.run, add]
    rw [checked_ok (x := x + n) ok.1]
    exact h _
  | wrap n k s =>
    obtain ⟨sum,nonneg,pos⟩ : defined (x + n) ∧ 0 ≤ x + n ∧ 0 < k := ok.2
    have r : rem (x + n) k = .ok (.int ((x + n) % k)) := by
      rw [rem, ite_eq_right (by omega), ite_eq_right (by omega), Int.tmod_eq_emod_of_nonneg nonneg]
      exact checked_ok ok.1
    simp only [Write.run, add]
    rw [checked_ok sum]
    change emit c s (rem (x + n) k) = _
    rw [r]
    exact h _

private theorem selected {a : Action} {c : Ctx} {x : Int}
    (h : a.stores c) (ok : (a.select x).valid x) :
    a.run c x = .done [row ((a.select x).value x)] false := by
  cases a with
  | single => exact stored h ok
  | branch pivot yes no =>
    simp only [Action.run, Action.select, Val.int.injEq] at *
    by_cases e : x = pivot
    · rw [ite_eq_left e] at ok
      rw [ite_eq_left e, decide_eq_true e]
      exact stored h.1 ok
    · rw [ite_eq_right e] at ok
      rw [ite_eq_right e, decide_eq_false e]
      exact stored h.2 ok

theorem transition {c starts p} (d : Dynamics c starts p) (o : Obligations p)
    {x} (hx : invariant x p.candidate) :
    ∃ y, step c (row x) = .done [row y] false ∧ invariant y p.candidate := by
  have ok := o.arithmetic x hx
  exact ⟨_, (d.stepEq x).trans (selected d.stores ok), o.preserve x hx ok⟩

private theorem cleanSlots {x ts} (h : invariant x ts) :
    ts.map (Test.observe x) = List.replicate ts.length (.verdict .holds) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨ht,rest⟩ := h
    rw [List.map_cons, ih rest, List.length_cons, List.replicate_succ]
    cases t <;> simp only [Test.holds] at ht <;>
      simp_all [Test.observe, predOf]

private theorem cleanList (n i : Nat) :
    let ps : List Pred := List.replicate n (.verdict .holds)
    ps.find? isGap = none ∧ firstIndex (· == .verdict .faults) i ps = none ∧
      firstIndex (· == .verdict .fails) i ps = none := by
  induction n generalizing i with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    simp only [List.replicate_succ]
    exact ih (i+1)

theorem establish {g model c starts p} (ready : load g model = .ready c starts)
    (d : Corresponds c starts p) (o : Obligations p) : Safe g model := by
  apply safe ready (fun v => ∃ x, v = row x ∧ invariant x p.candidate)
  · intro v hv
    exact ⟨_, List.mem_singleton.mp (d.init ▸ hv : v ∈ [row p.start]), o.initial⟩
  · rintro _ ⟨x,rfl,hx⟩ w hw
    obtain ⟨y,eq,hy⟩ := transition d.toDynamics o hx
    simp only [Follows, successors, eq, dedup, List.filter_nil, List.mem_singleton] at hw
    exact ⟨_,hw,hy⟩
  · rintro _ ⟨x,rfl,hx⟩
    obtain ⟨y,eq,_⟩ := transition d.toDynamics o hx
    obtain ⟨gap,fault,bad⟩ := cleanList p.requested.length 0
    simp [diagnose, eq, d.slots, cleanSlots (o.implies x hx), gap, fault, bad]

end F0
