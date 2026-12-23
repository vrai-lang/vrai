import MapRead

namespace TupleProof.FiniteMap
open SourceSem

def Filter.accept (v : Val) : Filter → Bool
  | .except a => decide (v ≠ a)
  | .either a b => decide (v = a) || decide (v = b)

def Ban.pass (b : Ban) (s : Shape) (xs : Row) (ij : Pair) :=
  !(decide (s.value xs ij.1 = b.left) && decide (s.value xs ij.2 = b.right))

private theorem all_eval {α} (vs : List α) (ev : α → Res Val) (f : α → Bool)
    (h : ∀ i, ev i = .ok (.bool (f i))) :
    allOf ev vs = .ok (.bool (vs.all f)) := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    rw [allOf,h,List.all_cons]
    cases f x <;> simp [ih]

theorem predicate_eval (b : Ban) (s : Shape) (xs : Row) :
    allOf (b.eval s xs) s.pairs = .ok (.bool (s.pairs.all (b.pass s xs))) := by
  apply all_eval
  intro ij
  unfold Ban.eval Ban.pass
  cases decide (s.value xs ij.1 = b.left) <;> rfl

def Arm.allows (a : Arm) (s : Shape) (xs : Row) :=
  a.helper.all fun f => s.indices.all fun i => f.accept (s.value xs i)

theorem guard_eval (a : Arm) (s : Shape) (c : Ctx) (xs : Row) (i : Nat) :
    a.guardEval s c xs i =
      .ok (.bool (a.test.test (s.value xs i) && a.allows s xs)) := by
  unfold Arm.guardEval Arm.allows
  cases a.helper with
  | none => cases Local.test (s.value xs i) a.test <;> rfl
  | some f =>
    have h : allOf (f.eval s xs) s.indices =
        .ok (.bool (s.indices.all fun j => f.accept (s.value xs j))) := by
      apply all_eval
      intro j
      cases f with
      | except => rfl
      | either u v =>
        simp only [Filter.eval,Filter.accept]
        cases decide (s.value xs j = u) <;> rfl
    dsimp only [Option.all]
    rw [h]
    cases Local.test (s.value xs i) a.test <;>
      cases s.indices.all (fun j => f.accept (s.value xs j)) <;> rfl

def Plan.inv (p : Plan) (xs : Row) :=
  p.shape.valid xs ∧ p.shape.pairs.all (p.ban.pass p.shape xs) = true

def Shape.affected (s : Shape) (k : Nat) :=
  s.pairs.filter fun ij => ij.1 == k || ij.2 == k

-- A write excludes a constructor at the written position by its new value.
-- Elsewhere the enabled universal guard may exclude it on the old row.
def Arm.excludes (a : Arm) (s : Shape) (k i : Nat) (v : Val) : Bool :=
  if i = k then decide (Val.ctor s.variant a.after .nil ≠ v)
  else a.helper.any fun f => !(f.accept v)

def Arm.check (a : Arm) (p : Plan) (k : Nat) :=
  decide (a.after < p.shape.cases.length) &&
  (p.shape.affected k).all fun ij =>
    a.excludes p.shape k ij.1 p.ban.left || a.excludes p.shape k ij.2 p.ban.right

private theorem unchanged (s : Shape) (xs : Row) (k i : Nat) (z : Int) (h : i ≠ k) :
    s.value (xs.set k z) i = s.value xs i := by
  simp [Shape.value,atI,Ne.symm h]

theorem unaffected (b : Ban) (s : Shape) (xs : Row) (k : Nat) (z : Int) (ij : Pair)
    (l : ij.1 ≠ k) (r : ij.2 ≠ k) :
    b.pass s (xs.set k z) ij = b.pass s xs ij := by
  rw [Ban.pass,Ban.pass,unchanged _ _ _ _ _ l,unchanged _ _ _ _ _ r]

private theorem excludes_ok (a : Arm) (s : Shape) (xs : Row) (k i : Nat) (v : Val)
    (hk : k < xs.length) (hi : i ∈ s.indices) (enabled : a.allows s xs = true)
    (h : a.excludes s k i v = true) :
    s.value (xs.set k (Int.ofNat a.after)) i ≠ v := by
  unfold Arm.excludes at h
  split at h
  · subst i
    simpa [Shape.value,atI,List.getElem?_set,hk,Shape.cell] using of_decide_eq_true h
  · rename_i ne
    rw [unchanged _ _ _ _ _ ne]
    unfold Arm.allows at enabled
    generalize a.helper = opt at enabled h
    cases opt with
    | none => contradiction
    | some f =>
      intro eq
      have pass := List.all_eq_true.mp enabled i hi
      rw [eq] at pass
      simp [pass] at h

theorem preserve_pairs (p : Plan) (xs : Row) (k : Nat) (a : Arm)
    (inv : p.inv xs) (hk : k ∈ p.shape.indices)
    (enabled : a.allows p.shape xs = true) (check : a.check p k = true) :
    p.inv (xs.set k (Int.ofNat a.after)) := by
  obtain ⟨bound,checks⟩ := Bool.and_eq_true_iff.mp check
  refine ⟨preserve _ _ inv.1 _ _ (of_decide_eq_true bound),List.all_eq_true.mpr ?_⟩
  intro ij mem
  by_cases touched : ij.1 = k ∨ ij.2 = k
  · have ha := List.all_eq_true.mp checks ij (List.mem_filter.mpr ⟨mem,by simpa using touched⟩)
    have len : k < xs.length := inv.1.1.symm ▸ List.mem_range.mp hk
    obtain ⟨i,hi,tail⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp tail
    rcases Bool.or_eq_true_iff.mp ha with left | right
    · simp [Ban.pass]
      exact Or.inl (excludes_ok a p.shape xs k i p.ban.left len hi enabled left)
    · simp [Ban.pass]
      exact Or.inr (excludes_ok a p.shape xs k j p.ban.right len hj enabled right)
  · rw [unaffected _ _ _ _ _ _ (fun h => touched (.inl h)) (fun h => touched (.inr h))]
    exact List.all_eq_true.mp inv.2 ij mem

def Call.arms : Call → List Arm
  | .one a => [a]
  | .many as => as

def Plan.check (p : Plan) :=
  p.starts.all (fun xs => p.shape.pairs.all (p.ban.pass p.shape xs)) &&
  p.shape.indices.all fun k => p.calls.all fun f => f.arms.all fun a => a.check p k

def Plan.holds (p : Plan) (v : Val) := ∃ xs, v = p.shape.row xs ∧ p.inv xs
def Plan.good (p : Plan) (r : Run) :=
  ∃ ws, r = .done ws false ∧ ∀ v ∈ ws, p.holds v

private theorem concat_good (p : Plan) (rs : List Run) (h : ∀ r ∈ rs, p.good r) :
    p.good (Run.concat rs) := by
  induction rs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons r rs ih =>
    simp only [List.forall_mem_cons] at h
    obtain ⟨vs,e,hv⟩ := h.1
    obtain ⟨ws,t,hw⟩ := ih h.2
    rw [Run.concat,e,t]
    exact ⟨vs ++ ws,rfl,fun v h => (List.mem_append.mp h).elim (hv v) (hw v)⟩

private theorem record_ok (s : Shape) (c : Ctx) (ok : s.checked c = true) (xs : Row)
    (h : s.valid xs) : record s c xs = .ok (s.row xs) := by
  have q := finish_ok s c ok xs h (.bool true)
  change (do let v ← record s c xs; pure (Val.bool true,v)) = Res.ok _ at q
  cases e : record s c xs <;> rw [e] at q <;> simp [Bind.bind,Res.bind,pure] at q
  exact congrArg Res.ok q

private theorem arm_good (p : Plan) (c : Ctx) (ok : p.shape.checked c = true)
    (xs : Row) (inv : p.inv xs) (k : Nat) (hk : k ∈ p.shape.indices)
    (a : Arm) (check : a.check p k = true) : p.good (a.run p.shape c xs k) := by
  rw [Arm.run,guard_eval]
  cases e : Local.test (p.shape.value xs k) a.test && a.allows p.shape xs with
  | false => exact ⟨[],rfl,by simp⟩
  | true =>
    have out := preserve_pairs p xs k a inv hk (Bool.and_eq_true_iff.mp e).2 check
    simp only [boolOf,record_ok _ _ ok _ out.1,Run.ofRes]
    refine ⟨_,rfl,?_⟩
    simp only [List.forall_mem_singleton]
    exact ⟨_,rfl,out⟩

theorem run_good (p : Plan) (c : Ctx) (ok : p.shape.checked c = true)
    (check : p.check = true) (xs : Row) (inv : p.inv xs) : p.good (p.run c xs) := by
  apply concat_good
  intro r hr
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hr
  apply concat_good
  rw [List.forall_mem_singleton]
  apply concat_good
  intro r hr
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
  have hit := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).2 k hk) f hf
  cases f with
  | one a => exact arm_good p c ok xs inv k hk a (List.all_eq_true.mp hit a (by simp [Call.arms]))
  | many as =>
    apply concat_good
    rw [List.forall_mem_singleton]
    apply concat_good
    intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact arm_good p c ok xs inv k hk a (List.all_eq_true.mp hit a ha)

private theorem raw {v : Val} {vs} (h : v ∈ dedup vs) : v ∈ vs := by
  induction vs with
  | nil => exact h
  | cons x xs ih =>
    rw [dedup,List.mem_cons] at h
    exact List.mem_cons.mpr (h.imp_right fun t => ih (List.mem_filter.mp t).1)

theorem establishContext {c starts} (p : Plan)
    (init : initial c starts = some (p.shape,p.starts))
    (off : c.frame.deadlock.enabled = false) (ok : p.shape.checked c = true)
    (bridge : p.source c) (check : p.check = true) : ContextSafe c starts := by
  apply byInvariant p.holds
  · intro v hv
    obtain ⟨back,valid⟩ := initial_sound init
    rw [back] at hv
    obtain ⟨xs,h,rfl⟩ := List.mem_map.mp hv
    exact ⟨xs,rfl,valid xs h,List.all_eq_true.mp (Bool.and_eq_true_iff.mp check).1 xs h⟩
  · rintro _ ⟨xs,rfl,inv⟩ v edge
    obtain ⟨ws,run,h⟩ := run_good p c ok check xs inv
    simp only [Follows,successors,(All.use bridge inv.1.1).2,run] at edge
    exact h v (raw edge)
  · rintro _ ⟨xs,rfl,inv⟩
    obtain ⟨ws,run,_⟩ := run_good p c ok check xs inv
    obtain ⟨ps,act⟩ := All.use bridge inv.1.1
    rw [diagnose,ps,predicate_eval,inv.2,act,run]
    simp [predOf,isGap,firstIndex,off]

theorem establish {g m c starts} (loaded : load g m = .ready c starts) (p : Plan)
    (init : initial c starts = some (p.shape,p.starts))
    (off : c.frame.deadlock.enabled = false) (ok : p.shape.checked c = true)
    (bridge : p.source c) (check : p.check = true) : Safe g m :=
  onGraph loaded (establishContext p init off ok bridge check)

end TupleProof.FiniteMap
