import SpecializationCases

/-! Source-to-checker certificates for SI-05. A queue representative remembers the
order of first requests. Its equivalence class permits a different diagnostic
typing log. Checking a row includes *both* the next request and final draining
from every log, so replacing the representative is safe even before a miss.
The checker gets one pending body per new request and needs a final empty poll. -/
namespace Independence.Source
open Surface

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

abbrev Log := Array (String × Span × Check.Ty)

def eraseLog (s : Check.St) : Check.St := {s with typed := #[]}

def reads (p : Profile) (s : Check.St) : Prop :=
  s.fnDefs.get? p.key = some (p.fn,p.unit) ∧
  s.callables.get? p.key = some (.fn p.params p.result) ∧
  p.sites.recorded (context s p.key p.unit p.fn)

theorem reads.present (h : reads p s) : p.Present s := ⟨h.1,h.2.1,h.2.2⟩

variable {α : Type}

def every (P : α → Prop) : List α → Prop
  | [] => True
  | a :: as => P a ∧ every P as

theorem every.get {P : α → Prop} {xs : List α} (h : every P xs) {a} (m : a ∈ xs) : P a := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [every] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact h.1
    · exact ih h.2 m

variable [DecidableEq α]

def advance (xs : List α) (a : α) := if a ∈ xs then xs else xs ++ [a]

def distinct (xs : List α) := xs.foldl advance []

theorem snoc (xs : List α) (a : α) :
    distinct (xs ++ [a]) = advance (distinct xs) a := by simp [distinct]

theorem spec (xs : List α) :
    (distinct xs).Nodup ∧ ∀ a, a ∈ distinct xs ↔ a ∈ xs := by
  obtain ⟨ys,rfl⟩ : ∃ ys : List α, ys.reverse = xs := ⟨xs.reverse,by simp⟩
  induction ys with
  | nil => exact ⟨.nil,fun _ => Iff.rfl⟩
  | cons a ys ih =>
    simp only [List.reverse_cons] at *
    rw [snoc,advance]
    split
    next m =>
      refine ⟨ih.1,fun x => ?_⟩
      simp only [List.mem_append,List.mem_singleton,← ih.2]
      exact (or_iff_left_of_imp fun e => e.symm ▸ m).symm
    next m =>
      refine ⟨?_,fun x => by simp only [List.mem_append,ih.2]⟩
      simp [List.nodup_append,ih.1]
      exact fun x hx e => m (e ▸ hx)

/-- A source-side resource condition. Repeated requests consume no new
pending-body slots. Recursive expression limits are checked in each row. -/
def Fits (xs : List α) := (distinct xs).length < checkDepth

/-- A finite computation rule for the kernel. Unlike a success guard this
retains propositional equality of the function syntax and all site records.
The equality on hits deliberately forgets the log. Misses must respect the
same equivalence. No transition beyond the supported budget is required. -/
def row (b : Batch α) (p : α → Profile) (domain xs : List α) (log : Log) : Prop :=
  match b.queue xs with
  | .error _ => False
  | .ok s =>
    let q := {s with typed := log}
    q.pending.length = xs.length ∧
    every (fun a =>
      if (advance xs a).length < checkDepth then
        (b.step q a).map eraseLog = (b.queue (advance xs a)).map eraseLog
      else True) domain ∧
    match Batch.finish q with
    | .error _ => False
    | .ok t => every (fun a => reads (p a) t) xs

variable {b : Batch α} {p : α → Profile} {domain xs ys : List α} {a : α}

def Rows (b : Batch α) (p : α → Profile) (domain : List α) : Prop :=
  ∀ xs : List α, xs.Nodup → xs ⊆ domain → xs.length < checkDepth →
    ∀ log, row b p domain xs log

theorem Rows.queued (h : Rows b p domain) (sub : xs ⊆ domain) (fit : Fits xs) :
    ∃ s log, b.queue (distinct xs) = .ok s ∧ b.queue xs = .ok {s with typed := log} ∧
      s.pending.length = (distinct xs).length := by
  obtain ⟨ys,rfl⟩ : ∃ ys : List α, ys.reverse = xs := ⟨xs.reverse,by simp⟩
  induction ys with
  | nil =>
    have r := h [] .nil (by simp) fit #[]
    change ∃ s log, b.queue [] = .ok s ∧ b.queue [] = _ ∧ _
    cases eq : b.queue [] with
    | error => simp [row,eq] at r
    | ok s =>
      simp only [row,eq] at r
      exact ⟨s,s.typed,rfl,rfl,r.1⟩
  | cons a ys ih =>
    simp only [List.reverse_cons] at *
    have sub' : ys.reverse ⊆ domain := fun _ m => sub (List.mem_append_left _ m)
    have ma : a ∈ domain := sub (by simp)
    have fit' : Fits ys.reverse := by
      unfold Fits at *
      rw [snoc,advance] at fit
      split at fit
      · exact fit
      · simp only [List.length_append,List.length_singleton] at fit
        omega
    obtain ⟨s,log,rep,run,_⟩ := ih sub' fit'
    have r := h (distinct ys.reverse) (spec ys.reverse).1 (fun x m => sub' (((spec ys.reverse).2 x).mp m)) fit' log
    simp only [row,rep] at r
    have step := every.get r.2.1 ma
    unfold Fits at fit
    rw [← snoc,ite_eq_left fit] at step
    have next := h _ (spec (ys.reverse ++ [a])).1 (fun x m => sub (((spec _).2 x).mp m)) fit #[]
    rw [Batch.snoc b ys.reverse a,run]
    change ∃ s log, _ ∧ b.step _ a = _ ∧ _
    cases eq : b.queue (distinct (ys.reverse ++ [a])) with
    | error => simp [row,eq] at next
    | ok u =>
      simp only [row,eq] at next
      rw [eq] at step
      cases e : b.step {s with typed := log} a with
      | error => simp [e,Except.map] at step
      | ok t =>
        simp only [e,Except.map,Except.ok.injEq] at step
        have lift := congrArg (fun z : Check.St => {z with typed := t.typed}) step
        exact ⟨u,t.typed,rfl,congrArg Except.ok lift,next.1⟩

theorem Rows.recorded (h : Rows b p domain) (sub : xs ⊆ domain) (fit : Fits xs) :
    ∃ t, b.check xs = .ok t ∧ ∀ a ∈ xs, (p a).Present t := by
  obtain ⟨s,log,rep,run,_⟩ := h.queued sub fit
  have r := h (distinct xs) (spec xs).1 (fun x m => sub (((spec xs).2 x).mp m)) fit log
  simp only [row,rep] at r
  rw [Batch.check,run]
  change ∃ t, Batch.finish {s with typed := log} = .ok t ∧ _
  cases eq : Batch.finish {s with typed := log} with
  | error => simp [eq] at r
  | ok t =>
    simp only [eq] at r
    exact ⟨t,rfl,fun a m => (every.get r.2.2 (((spec xs).2 a).mpr m)).present⟩

theorem Rows.stable (h : Rows b p domain) (l : xs ⊆ domain) (r : ys ⊆ domain)
    (fx : Fits xs) (fy : Fits ys) (mx : a ∈ xs) (my : a ∈ ys) (fuel : Nat) :
    b.code xs (p a).key fuel = b.code ys (p a).key fuel := by
  obtain ⟨s,ls,ps⟩ := h.recorded l fx
  obtain ⟨t,rt,pt⟩ := h.recorded r fy
  rw [Batch.code,Batch.code,ls,rt]
  exact Profile.stable (ps a mx) (pt a my) fuel

end Independence.Source
