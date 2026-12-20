import SpecializationGeneralEnsure

/-! A source-only work calculation. One job per method per distinct
resolved tuple. String key separation is checked separately, so two
different resolved identities cannot silently alias in the translation. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

structure Inputs (c : Catalog) (domain : Call → Prop) : Prop where
  well : c.Well
  valid : ∀ q, domain q → q.Valid c
  separate : ∀ p, domain p → ∀ q, domain q →
    ∀ f ∈ (c.spec p).owner.methods, ∀ g ∈ (c.spec q).owner.methods,
      (c.spec p).key f = (c.spec q).key g → (c.spec p).id = (c.spec q).id

structure Plan where
  count : Nat := 0
  seen : List ((String × List Ty) × Ty) := []
  jobs : List Job := []

def Plan.add (p : Plan) (r : Spec) : Plan :=
  ⟨p.count+1,(r.id,.def_ p.count) :: p.seen,p.jobs ++ r.work p.count⟩

def Plan.next (p : Plan) (r : Spec) : Plan :=
  if (p.seen.lookup r.id).isSome then p else p.add r

def Catalog.plan (c : Catalog) (xs : List Call) :=
  xs.foldl (fun p q => p.next (c.spec q)) ({} : Plan)

/-- Include the final poll that exits the production loop. -/
def Catalog.rounds (c : Catalog) (xs : List Call) := (c.plan xs).jobs.length + 1

def Job.From (j : Job) (c : Catalog) (a : Call → Prop) :=
  ∃ q, a q ∧ j.spec = c.spec q ∧ j.decl ∈ j.spec.owner.methods

structure Plan.Sound (p : Plan) (c : Catalog) (a : Call → Prop) : Prop where
  slots : ∀ k t, p.seen.lookup k = some t → ∃ i, i < p.count ∧ t = .def_ i
  queued : ∀ q, a q → ∀ t, p.seen.lookup (c.spec q).id = some t →
    ∃ i, t = .def_ i ∧ ∀ f ∈ (c.spec q).owner.methods, Job.mk (c.spec q) f i ∈ p.jobs
  origin : ∀ j ∈ p.jobs, j.From c a ∧ p.seen.lookup j.spec.id = some (.def_ j.slot)
  unique : (p.jobs.map Job.key).Nodup

variable {c : Catalog} {a : Call → Prop} {p : Plan} {q : Call}

theorem nodupKeys (r : Spec) (nd : (r.owner.methods.map Decl.method).Nodup) :
    (r.owner.methods.map r.key).Nodup := by
  suffices ∀ ds : List Decl, (ds.map Decl.method).Nodup → (ds.map r.key).Nodup from this _ nd
  intro ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.nodup_cons]
    intro h
    refine ⟨?_,ih h.2⟩
    intro m
    obtain ⟨e,he,eq⟩ := List.mem_map.mp m
    apply h.1
    exact List.mem_map.mpr ⟨e,he,(String.append_right_inj _).mp eq⟩

theorem workKeys (r : Spec) (i : Nat) :
    (r.work i).map Job.key = r.owner.methods.map r.key := by
  simp only [Spec.work,Spec.jobs,List.map_map]
  rfl

theorem Plan.Sound.disjoint (h : p.Sound c a) (w : Inputs c a) (hq : a q)
    (miss : p.seen.lookup (c.spec q).id = none) :
    ∀ k ∈ p.jobs.map Job.key, ∀ l ∈ (c.spec q).owner.methods.map (c.spec q).key, k ≠ l := by
  intro k hk l hl eq
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hl
  obtain ⟨⟨x,hx,e,hf⟩,hit⟩ := h.origin j hj
  unfold Job.key at eq
  rw [e] at hf eq hit
  rw [w.separate _ hx _ hq _ hf _ hg eq,miss] at hit
  contradiction

theorem Plan.Sound.add (h : p.Sound c a) (w : Inputs c a) (hq : a q)
    (miss : p.seen.lookup (c.spec q).id = none) : (p.add (c.spec q)).Sound c a := by
  have ne (k t) (hit : p.seen.lookup k = some t) : k ≠ (c.spec q).id := by
    intro e
    rw [e,miss] at hit
    contradiction
  constructor
  · intro k t hit
    by_cases e : k = (c.spec q).id
    · simp only [Plan.add,e,List.lookup_cons_self,Option.some.injEq] at hit
      exact ⟨p.count,Nat.lt_succ_self _,hit.symm⟩
    · simp only [Plan.add,List.lookup_cons,beq_eq_false_iff_ne.mpr e] at hit
      obtain ⟨i,hi,eq⟩ := h.slots _ _ hit
      exact ⟨i,Nat.lt_succ_of_lt hi,eq⟩
  · intro x hx t hit
    by_cases e : (c.spec x).id = (c.spec q).id
    · simp only [Plan.add,e,List.lookup_cons_self,Option.some.injEq] at hit
      rw [w.well.resolved (w.valid x hx) (w.valid q hq) e]
      exact ⟨_,hit.symm,fun f hf => List.mem_append_right _
        (List.mem_map.mpr ⟨f,hf,rfl⟩)⟩
    · simp only [Plan.add,List.lookup_cons,beq_eq_false_iff_ne.mpr e] at hit
      obtain ⟨i,eq,yes⟩ := h.queued x hx t hit
      exact ⟨i,eq,fun f hf => List.mem_append_left _ (yes f hf)⟩
  · intro j hj
    rcases List.mem_append.mp hj with old|new
    · obtain ⟨src,hit⟩ := h.origin j old
      exact ⟨src,by simp only [Plan.add,List.lookup_cons,beq_eq_false_iff_ne.mpr (ne _ _ hit),hit]⟩
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp new
      exact ⟨⟨q,hq,rfl,hf⟩,List.lookup_cons_self⟩
  · rw [Plan.add,List.map_append,workKeys,List.nodup_append]
    exact ⟨h.unique,nodupKeys _ (w.well.methods _ (w.valid q hq).2.1),h.disjoint w hq miss⟩

theorem snoc {α : Type} {P : List α → Prop} (nil : P [])
    (step : ∀ l x, P l → P (l ++ [x])) (xs : List α) : P xs := by
  suffices ∀ ys : List α, P (ys.reverse) by simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => exact nil
  | cons x l ih => rw [List.reverse_cons]; exact step _ _ ih

theorem Plan.Sound.next (h : p.Sound c a) (w : Inputs c a) (hq : a q) :
    (p.next (c.spec q)).Sound c a := by
  cases eq : p.seen.lookup (c.spec q).id with
  | some t => simpa [Plan.next,eq] using h
  | none => simpa [Plan.next,eq] using h.add w hq eq

theorem Plan.contains (p : Plan) (r : Spec) (k : String × List Ty) :
    ((p.next r).seen.lookup k).isSome = true ↔
      k = r.id ∨ (p.seen.lookup k).isSome = true := by
  by_cases same : k = r.id
  · cases eq : p.seen.lookup r.id <;> simp [same,next,eq,add]
  · cases eq : p.seen.lookup r.id <;>
      simp [next,eq,same,add,List.lookup_cons,beq_eq_false_iff_ne.mpr same]

def All (a : Call → Prop) (xs : List Call) := ∀ x ∈ xs, a x

theorem All.init {xs : List Call} (h : All a (xs ++ [q])) : All a xs :=
  fun _ hx => h _ (List.mem_append_left _ hx)

theorem All.last {xs : List Call} (h : All a (xs ++ [q])) : a q :=
  h _ (List.mem_append_right _ List.mem_cons_self)

theorem Catalog.plan_snoc (c : Catalog) (xs : List Call) (q : Call) :
    c.plan (xs ++ [q]) = (c.plan xs).next (c.spec q) := by
  simp [plan,List.foldl_append]

theorem Inputs.planned (h : Inputs c a) (xs : List Call) (valid : All a xs) :
    (c.plan xs).Sound c a ∧
    ∀ k, ((c.plan xs).seen.lookup k).isSome = true ↔ ∃ q ∈ xs, k = (c.spec q).id := by
  induction xs using snoc with
  | nil =>
    refine ⟨⟨?_,?_,?_,by simp [Catalog.plan]⟩,?_⟩ <;> simp [Catalog.plan]
  | step xs q ih =>
    rw [Catalog.plan_snoc]
    obtain ⟨old,mem⟩ := ih valid.init
    refine ⟨old.next h valid.last,?_⟩
    intro k
    rw [Plan.contains,mem]
    simp only [List.mem_append,List.mem_singleton,or_and_right,exists_or,exists_eq_left]
    exact or_comm

theorem Inputs.job (h : Inputs c a) {xs : List Call} (valid : All a xs)
    (m : q ∈ xs) (f : Decl) (hf : f ∈ (c.spec q).owner.methods) :
    ∃ i, Job.mk (c.spec q) f i ∈ (c.plan xs).jobs := by
  obtain ⟨sound,mem⟩ := h.planned xs valid
  obtain ⟨t,hit⟩ := Option.isSome_iff_exists.mp ((mem _).mpr ⟨q,m,rfl⟩)
  obtain ⟨i,_,jobs⟩ := sound.queued q (valid _ m) t hit
  exact ⟨i,jobs _ hf⟩

end Independence.General
