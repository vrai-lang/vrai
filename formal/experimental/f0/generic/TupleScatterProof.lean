import TupleBatch
import TupleScatter

namespace TupleProof.Scatter
open SourceSem F0.Canonical

def Local (r : Row) (i : Nat) : Prop :=
  (r.x i = 0 ∨ r.x i = 1) ∧ (r.y i = 0 ∨ r.y i = 1) ∧ r.pc i < 3 ∧
    (r.pc i ≠ 0 → r.x i = 1)

def Done (l : Layout) (r : Row) := ∀ i ∈ l.keys, r.pc i = 2
def Mark (l : Layout) (r : Row) := ∃ i ∈ l.keys, r.y i = 1
def Inv (l : Layout) (r : Row) := (∀ i ∈ l.keys, Local r i) ∧ (Done l r → Mark l r)
def Holds (l : Layout) (v : Val) := ∃ r, v = l.row r ∧ Inv l r

variable {l : Layout} {c : Context} {r : Row} {i : Nat}

theorem initial (b : Bridge l c) : Inv l emptyRow := by
  refine ⟨fun _ _ => by simp [Local,emptyRow], fun h => ?_⟩
  cases h 0 b.nonempty

theorem publish_ok (inv : Inv l r) (hi : i ∈ l.keys) : Inv l (publish r i) := by
  constructor
  · intro j hj
    by_cases h : j = i
    · simp [h,Local,publish,put,(inv.1 i hi).2.1]
    · simpa [Local,publish,put,h] using inv.1 j hj
  · intro done
    have := done i hi
    simp [publish,put] at this

-- Last writer: the selected read key was either the writer itself
-- (enabled by its phase) or an unchanged, already finished index.
theorem gather_ok (b : Bridge l c) (inv : Inv l r) (hi : i ∈ l.keys)
    (enabled : r.pc i = 1) : Inv l (gather l r i) := by
  have routed := of_decide_eq_true (List.all_eq_true.mp b.route i hi)
  constructor
  · intro j hj
    by_cases h : j = i
    · subst j
      have hx := (inv.1 i hi).2.2.2 (by omega)
      simp [Local,gather,put,hx,(inv.1 (l.route i) routed).1]
    · simpa [Local,gather,put,h] using inv.1 j hj
  · intro done
    refine ⟨i,hi,?_⟩
    simp only [gather,put,↓reduceIte]
    apply (inv.1 _ routed).2.2.2
    by_cases h : l.route i = i
    · rw [h,enabled]; decide
    · have := done _ routed
      simp [gather,put,h] at this
      omega

private theorem roundtrip (vs : List Val) : (Vals.ofList vs).toList = vs := by
  induction vs <;> simp_all [Vals.toList,Vals.ofList]

private theorem every {α} (xs : List α) (f : α → Val) (p : Val → Res Bool)
    (ok : ∀ x ∈ xs, p (f x) = .ok true) : allOk p (xs.map f) = .ok true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at ok
    rw [List.map_cons,allOk,ok.1]
    exact ih ok.2

private theorem table_ok (l : Layout) (ctx : Ctx) (m : Mode) (ty : VTy) (f : Nat → Val)
    (ok : ∀ i ∈ l.keys, checkValue ctx m 15 ty (f i) = .ok true) :
    checkValue ctx m checkDepth (.map (.range 0 ((l.n : Int)-1)) ty) (l.table f) = .ok true := by
  have keys : allOk (checkValue ctx m 15 (.range 0 ((l.n : Int)-1)))
      (l.keys.map fun i => Val.int (Int.ofNat i)) = .ok true := by
    apply every
    intro i hi
    have := List.mem_range.mp hi
    simp [checkValue,show (i : Int) ≤ (l.n : Int)-1 by omega]
  unfold checkDepth Layout.table
  rw [checkValue,roundtrip,roundtrip,keys]
  exact every _ _ _ ok

theorem emit_ok (b : Bridge l c) (inv : Inv l r) : emit l c.ctx r = .ok (l.row r) := by
  have h : checkValue c.ctx .nat checkDepth l.tagTy (l.tags r) = .ok true := by
    apply table_ok
    intro i hi
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp b.tags (r.pc i)
      (List.mem_range.mpr (inv.1 i hi).2.2.1))).1
  unfold emit narrowV
  rw [h]
  rfl

theorem bounds_ok (b : Bridge l c) (inv : Inv l r) :
    bounds l c.ctx r = .ok (some (.verdict .holds)) := by
  let ctx : Ctx := ⟨c.ctx.frame,[]⟩
  have good (x : Nat → Int) (hx : ∀ i ∈ l.keys, x i = 0 ∨ x i = 1) :
      checkValue ctx .range checkDepth l.intTy (l.data x) = .ok true := by
    apply table_ok
    intro i hi
    rcases hx i hi with h|h <;> rw [h] <;> rfl
  have pc : checkValue ctx .range checkDepth l.tagTy (l.tags r) = .ok true := by
    apply table_ok
    intro i hi
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp b.tags (r.pc i)
      (List.mem_range.mpr (inv.1 i hi).2.2.1))).2
  dsimp only [bounds]
  rw [good r.x (fun i hi => (inv.1 i hi).1),good r.y (fun i hi => (inv.1 i hi).2.1),pc]
  rfl

private theorem all_eval (ks : List Nat) (ev : Nat → Res Val) (f : Nat → Bool)
    (h : ∀ i ∈ ks, ev i = .ok (.bool (f i))) :
    allOf ev ks = .ok (.bool (ks.all f)) := by
  induction ks with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    rw [allOf,h.1,List.all_cons]
    cases f x <;> simp [ih h.2]

private theorem any_eval (ks : List Nat) (f : Nat → Bool) :
    anyOf (fun i => .ok (.bool (f i))) ks = .ok (.bool (ks.any f)) := by
  induction ks with
  | nil => rfl
  | cons x xs ih =>
    rw [anyOf,List.any_cons]
    cases f x <;> simp [ih]

theorem finish_eval (l : Layout) (r : Row) :
    finished l r = .ok (.bool (l.keys.all (test l r 2))) :=
  all_eval _ _ _ (fun _ _ => rfl)

theorem finish_iff : l.keys.all (test l r 2) = true ↔ Done l r := by
  simp [test,Layout.tag,Done]

theorem published_ok (inv : Inv l r) : published l r = .ok (.bool true) := by
  unfold published
  rw [all_eval _ _ (fun _ => true)]
  · simp
  intro i hi
  by_cases h : l.tag (r.pc i) ∈ [l.tag 1,l.tag 2]
  · have hn : r.pc i ≠ 0 := by simp [Layout.tag] at h; omega
    simp [impliesV,h,(inv.1 i hi).2.2.2 hn,boolOf,Bind.bind,Res.bind,pure]
  · simp [impliesV,h,boolOf,Bind.bind,Res.bind,pure]

theorem mark_ok (h : Mark l r) : existsMark l r = .ok (.bool true) := by
  unfold existsMark
  rw [any_eval]
  simpa [Layout.tag,Mark] using h

theorem requests_ok (inv : Inv l r) :
    progress l r = .ok (.bool true) ∧ assertion l r = .ok (.bool true) := by
  unfold progress assertion
  rw [finish_eval,published_ok inv]
  cases h : l.keys.all (test l r 2) with
  | true =>
    have done := finish_iff.mp h
    have q : l.keys.any (fun i => decide (l.tag (r.pc i) ≠ l.tag 2)) = false := by
      simp [List.any_eq_false]
      exact fun i hi => congrArg l.tag (done i hi)
    rw [any_eval,q,mark_ok (inv.2 done)]
    exact ⟨rfl,rfl⟩
  | false =>
    have q : l.keys.any (fun i => decide (l.tag (r.pc i) ≠ l.tag 2)) = true := by
      have ne : ¬ Done l r := fun e => by simp [finish_iff.mpr e] at h
      simpa [List.any_eq_true,Layout.tag,Done] using ne
    rw [any_eval,q]
    exact ⟨rfl,rfl⟩

open TupleProof.Batch

private theorem branch_ok (b : Bridge l c) {flag : Bool}
    (h : flag = true → Inv l r) : Good (Holds l) (branch flag (emit l c.ctx r)) := by
  cases flag with
  | false => exact ⟨[],rfl,by simp⟩
  | true =>
    rw [emit_ok b (h rfl)]
    exact ⟨_,rfl,by simp only [List.forall_mem_singleton]; exact ⟨_,rfl,h rfl⟩⟩

theorem batch_ok (b : Bridge l c) (inv : Inv l r) : Good (Holds l) (batch l c.ctx r) := by
  apply Batch.concat
  rw [List.forall_mem_singleton]
  apply Batch.concat
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  constructor
  · apply Batch.concat
    intro a ha
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ha
    apply Batch.concat
    rw [List.forall_mem_singleton]
    apply Batch.concat
    rw [List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨branch_ok b (fun _ => publish_ok inv hk),
      branch_ok b (fun h => gather_ok b inv hk (by simpa [test,Layout.tag] using h))⟩
  · unfold stutter
    rw [finish_eval]
    cases l.keys.all (test l r 2)
    · exact ⟨[],rfl,by simp⟩
    · exact ⟨[l.row r],rfl,by simp only [List.forall_mem_singleton]; exact ⟨_,rfl,inv⟩⟩

theorem live (b : Bridge l c) (inv : Inv l r) : batch l c.ctx r ≠ .done [] false := by
  intro h
  unfold batch at h
  have a := Batch.empty h
  rw [List.forall_mem_singleton] at a
  have arms := Batch.empty a
  have allDone : Done l r := by
    intro j hj
    have pairOff := Batch.empty (arms _ (List.mem_cons_self ..)) (pair l c.ctx r j)
      (List.mem_map.mpr ⟨j,hj,rfl⟩)
    unfold pair at pairOff
    have p := Batch.empty pairOff
    rw [List.forall_mem_singleton] at p
    have off := Batch.empty p
    have first := off _ (List.mem_cons_self ..)
    have second := off _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have valid := (inv.1 j hj).2.2.1
    by_cases h0 : r.pc j = 0
    · rw [emit_ok b (publish_ok inv hj), show test l r 0 j = true by simp [test,h0]] at first
      cases first
    by_cases h1 : r.pc j = 1
    · rw [emit_ok b (gather_ok b inv hj h1), show test l r 1 j = true by simp [test,h1]] at second
      cases second
    omega
  have last := arms _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  unfold stutter at last
  rw [finish_eval,finish_iff.mpr allDone] at last
  cases last

theorem clean (b : Bridge l c) (inv : Inv l r) :
    c.diagnostic (l.row r) = .ok none := by
  obtain ⟨ws,run,_⟩ := batch_ok b inv
  have ne : ws ≠ [] := fun e => live b inv (by rw [run,e])
  have tr : c.transition (l.row r) = .done ws false := by
    rw [Context.transition,b.actions,run]
  obtain ⟨s,gap⟩ := b.gap r
  have prior : diagnose c.ctx (l.row r) = .gap (.construct "bounded table key" s) := by
    rw [diagnose,b.actions,run,preds,gap]
    rfl
  rw [Context.diagnostic,prior]
  have ds := b.records
  generalize declarations c = decl at ds
  rw [ds]
  change Eval.diagnostic c.ctx decl (l.row r) (c.transition (l.row r)) = .ok none
  have e : decl = declarations c := by unfold declarations; rw [ds]
  subst decl
  unfold Eval.diagnostic
  rw [b.marked,bounds_ok b inv,tr]
  have req := b.requests r
  rw [(requests_ok inv).1,(requests_ok inv).2] at req
  have eq := congrArg (List.map predOf) req
  unfold checks at eq
  rw [List.map_map] at eq
  simp only [Function.comp_def] at eq
  rw [eq]
  simp [ExpandedSystem.priority,predOf,isGap,firstIndex,ne]

theorem establish {g m scope} (bound : Bound g m scope c) (b : Bridge l c) :
    F0.Canonical.Safe g m scope := by
  apply inductionSafe bound (Holds l)
  · intro v hv
    rw [b.start,List.mem_singleton] at hv
    exact ⟨_,hv,initial b⟩
  · rintro _ ⟨r,rfl,inv⟩ w edge
    obtain ⟨ws,run,h⟩ := batch_ok b inv
    rw [Context.edges,Context.transition,b.actions,run] at edge
    exact h w (Batch.raw edge)
  · rintro _ ⟨r,rfl,inv⟩
    exact clean b inv

end TupleProof.Scatter

macro "scatter_bridge" : tactic => `(tactic| (
  constructor
  · rfl
  · exact List.mem_cons_self
  · rfl
  · rfl
  · intro r; exact ⟨_,rfl⟩
  · intro r; rfl
  · intro r; rfl
  · intro r; rfl
  · rfl))
