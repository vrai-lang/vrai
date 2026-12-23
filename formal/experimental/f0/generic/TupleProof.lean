import TupleRead

namespace TupleProof
open SourceSem

-- Curry the tuple so a closed layout generates one symbolic integer per
-- column. This recursion is on arity, never on values.
def All : Nat → (Row → Prop) → Prop
  | 0, f => f []
  | n+1, f => ∀ x : Int, All n (fun xs => f (x :: xs))

theorem All.use {n f} (h : All n f) {xs : Row} (len : xs.length = n) : f xs := by
  subst n
  induction xs generalizing f with
  | nil => exact h
  | cons x xs ih => exact ih (f := fun ys => f (x :: ys)) (h x)

def Update.stores (l : Layout) (c : Ctx) (xs : Row) (u : Update) :=
  u.emit l c xs (fun w => .ok (w.output xs)) = .done [l.row (u.result l xs)] false

def Rule.stores (l : Layout) (c : Ctx) (xs : Row) (r : Rule) :=
  (∀ u ∈ r.yes.items, u.stores l c xs) ∧ ∀ u ∈ r.no.items, u.stores l c xs

structure Bridge (c : Ctx) (starts : List Val) (p : Program) : Prop where
  fields : schema c.frame = some p.layout
  init : starts = p.starts.map p.layout.row
  deadlock : c.frame.deadlock.enabled = p.deadlock
  source : All p.layout.names.length fun xs =>
    step c (p.layout.row xs) = p.actions.run p.layout c xs ∧
    preds c (p.layout.row xs) = p.requested.map (Test.observe xs) ∧
    ∀ r ∈ p.actions.rules, r.stores p.layout c xs

def Program.inv (p : Program) (xs : Row) :=
  xs.length = p.layout.names.length ∧ (∀ z ∈ xs, F0.defined z) ∧
  validAtoms p.layout.kinds xs ∧ ∀ t ∈ p.candidate, t.observe xs = .verdict .holds

def Rule.outputs (l : Layout) (xs : Row) (r : Rule) : List Row :=
  (r.choose xs).items.map fun u => u.result l xs

def Program.outputs (p : Program) (xs : Row) :=
  p.actions.rules.flatMap (Rule.outputs p.layout xs)

def Program.defined (p : Program) (xs : Row) :=
  ∀ r ∈ p.actions.rules, ∀ u ∈ (r.choose xs).items, ∀ f ∈ u.fields, f.2.valid xs

structure Obligations (p : Program) : Prop where
  initial : ∀ xs ∈ p.starts, p.inv xs
  defined : All p.layout.names.length fun xs => p.inv xs → p.defined xs
  preserve : All p.layout.names.length fun xs => p.inv xs → ∀ ys ∈ p.outputs xs, p.inv ys
  implies : All p.layout.names.length fun xs => p.inv xs →
    ∀ t ∈ p.requested, t.observe xs = .verdict .holds
  progress : All p.layout.names.length fun xs => p.inv xs →
    p.deadlock = true → p.outputs xs ≠ []

private theorem checked_ok {x} (h : F0.defined x) : checked x = .ok (.int x) := by
  have r : inRange x = true := by simpa [inRange,F0.defined] using h
  simp [checked,r]

theorem Write.correct {w : Write} {xs} (h : w.valid xs) :
    w.eval xs = .ok (w.output xs) := by
  induction w with
  | branch g a b ha hb =>
    cases e : g.test xs
    · simp only [Write.valid,e,Bool.false_eq_true,ite_false] at h
      rw [Write.eval,Write.output,e]
      exact hb h
    · simp only [Write.valid,e,ite_true] at h
      rw [Write.eval,Write.output,e]
      exact ha h
  | atom | put | copy => rfl
  | reflect | shift => exact checked_ok h
  | wrap i d k =>
    obtain ⟨sum,lo,pos⟩ : F0.defined (atI xs i + d) ∧ 0 ≤ atI xs i + d ∧ 0 < k := h.2
    rw [Write.eval,add,checked_ok sum]
    change rem (atI xs i + d) k = _
    rw [rem,ite_eq_right (by omega),ite_eq_right (by omega),Int.tmod_eq_emod_of_nonneg lo]
    exact checked_ok h.1

private theorem written {xs} {fs : List (String × Write)}
    (ok : ∀ f ∈ fs, f.2.valid xs) :
    mapM' (fun (k,w) => do pure (k,← w.eval xs)) fs =
    mapM' (fun (k,w) => do pure (k,← (Res.ok (w.output xs)))) fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.forall_mem_cons] at ok
    simp only [mapM',Write.correct ok.1,ih ok.2]

private theorem batch_correct {l c xs b} (store : ∀ u ∈ Batch.items b, u.stores l c xs)
    (ok : ∀ u ∈ b.items, ∀ f ∈ u.fields, f.2.valid xs) :
    b.run l c xs = .done ((b.items.map fun u => u.result l xs).map l.row) false := by
  have enabled {u : Update} (s : u.stores l c xs) (h : ∀ f ∈ u.fields, f.2.valid xs) :
      u.emit l c xs (Write.eval xs) = .done [l.row (u.result l xs)] false := by
    unfold Update.stores Update.emit at s
    rw [Update.emit,written h]
    exact s
  cases b with
  | one u => exact enabled (store u (by simp [Batch.items])) (ok u (by simp [Batch.items]))
  | many us =>
    simp only [Batch.run,Batch.items] at *
    induction us with
    | nil => rfl
    | cons u us ih =>
      simp only [List.forall_mem_cons] at store ok
      simp only [List.map_cons,Run.concat,enabled store.1 ok.1,ih store.2 ok.2]
      rfl

private theorem one {l c xs r} (store : Rule.stores l c xs r)
    (ok : ∀ u ∈ (r.choose xs).items, ∀ f ∈ u.fields, f.2.valid xs) :
    r.run l c xs = .done ((r.outputs l xs).map l.row) false := by
  unfold Rule.outputs Rule.run
  unfold Rule.choose at *
  cases h : r.guard.test xs
  · simp only [h,Bool.false_eq_true,ite_false] at ok
    exact batch_correct store.2 ok
  · simp only [h,ite_true] at ok
    exact batch_correct store.1 ok

theorem transition {p c starts} (d : Bridge c starts p) (o : Obligations p)
    {xs} (h : p.inv xs) :
    step c (p.layout.row xs) = .done ((p.outputs xs).map p.layout.row) false := by
  obtain ⟨act,_,store⟩ := d.source.use h.1
  have each := fun r hr => one (store r hr) (o.defined.use h.1 h r hr)
  rw [act,Program.outputs]
  cases e : p.actions with
  | one r =>
    rw [e] at each
    simpa [Actions.rules,Actions.run] using each r (by simp [Actions.rules])
  | any rs =>
    rw [e] at each
    simp only [Actions.rules] at each
    have many : Run.concat (rs.map (Rule.run p.layout c xs)) =
        .done ((rs.flatMap (Rule.outputs p.layout xs)).map p.layout.row) false := by
      clear e
      induction rs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.forall_mem_cons] at each
        simp [Run.concat,each.1,ih each.2,Run.join]
    simp [Actions.run,Actions.rules,Run.concat,many,Run.join]

private theorem raw_mem {v : Val} {ws} (h : v ∈ dedup ws) : v ∈ ws := by
  induction ws with
  | nil => exact h
  | cons a as ih =>
    rw [dedup,List.mem_cons] at h
    exact List.mem_cons.mpr (h.imp_right fun t => ih (List.mem_filter.mp t).1)

private theorem clean {xs : Row} {ts : List Test} (ok : ∀ t ∈ ts, t.observe xs = .verdict .holds)
    (i : Nat) :
    let ps := ts.map (Test.observe xs)
    ps.find? isGap = none ∧ firstIndex (· == .verdict .faults) i ps = none ∧
      firstIndex (· == .verdict .fails) i ps = none := by
  induction ts generalizing i with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons t ts ih =>
    simp only [List.forall_mem_cons] at ok
    simp only [List.map_cons,ok.1]
    exact ih ok.2 (i+1)

/-- The engine consumes an initialized context. Only the graph adapter
    needs to know which loader produced it. -/
def ContextSafe (c : Ctx) (starts : List Val) : Prop :=
  ∀ v, Reachable c starts v → diagnose c v = .ok none

theorem byInvariant {c : Ctx} {starts : List Val} (I : Val → Prop)
    (initial : ∀ v ∈ starts, I v)
    (preserve : ∀ v, I v → ∀ w, Follows c v w → I w)
    (clean : ∀ v, I v → diagnose c v = .ok none) :
    ContextSafe c starts := by
  intro v reached
  apply clean
  induction reached with
  | start h => exact initial _ h
  | step _ edge ih => exact preserve _ ih _ edge

theorem onGraph {g m c starts} (ready : load g m = .ready c starts)
    (proof : ContextSafe c starts) : Safe g m := by
  unfold Safe
  rw [ready]
  exact proof

theorem establishContext {c starts p}
    (d : Bridge c starts p) (o : Obligations p) : ContextSafe c starts := by
  apply byInvariant (fun v => ∃ xs, v = p.layout.row xs ∧ p.inv xs)
  · intro v hv
    rw [d.init] at hv
    obtain ⟨xs,mem,rfl⟩ := List.mem_map.mp hv
    exact ⟨xs,rfl,o.initial xs mem⟩
  · rintro _ ⟨xs,rfl,h⟩ w edge
    simp only [Follows,successors,transition d o h] at edge
    obtain ⟨ys,mem,rfl⟩ := List.mem_map.mp (raw_mem edge)
    exact ⟨_,rfl,o.preserve.use h.1 h ys mem⟩
  · rintro _ ⟨xs,rfl,h⟩
    obtain ⟨gap,fault,bad⟩ := clean (o.implies.use h.1 h) 0
    have live := o.progress.use h.1 h
    simp [diagnose,transition d o h,(d.source.use h.1).2.1,gap,fault,bad,d.deadlock]
    exact live

theorem establish {g m c starts p} (ready : load g m = .ready c starts)
    (d : Bridge c starts p) (o : Obligations p) : Safe g m :=
  onGraph ready (establishContext d o)

end TupleProof
