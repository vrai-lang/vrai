import SymInduct

/-!
Split a nondeterministic action into independent checks of its branches. A guard
on one participant should not force the symbolic evaluator to decide the guards
of all the others. Splitting preserves the complete run, including faults.
-/
namespace F0.V11.QInd
open Sym

structure Job where
  fuel : Nat
  env : List Sv
  act : Act

def Job.exec (p : Prog) (ρ : Nat → V) (j : Job) : Run :=
  run p j.fuel (insts ρ j.env) j.act

def Job.tryRun (p : Prog) (c : Cube) (j : Job) : Srun :=
  (sinterp p c j.fuel).rn j.env j.act

theorem Job.exactly {p c ρ j ws} (sat : Cube.Sat c ρ) (h : Job.tryRun p c j = .done ws false) :
    Job.exec p ρ j = .done (insts ρ ws) false := by
  have a := (mirror (p := p) sat j.fuel).rn j.env j.act
  unfold Job.tryRun at h
  rw [h] at a
  exact a

def blank : Cube := ⟨[], []⟩

theorem blank_sat (ρ) : blank.Sat ρ :=
  ⟨fun _ _ h => (by cases h), fun _ m => by cases m⟩

/-- Only peel off choices or calls that can be resolved with all cells unknown. -/
def children (p : Prog) : Job → Option (List Job)
  | ⟨n+1, env, .arms as⟩ => some (as.map fun a => ⟨n, env, a⟩)
  | ⟨n+1, env, .any d a⟩ =>
    match sElements blank (sev p blank n env d) with
    | .ok vs => some (vs.map fun v => ⟨n, v :: env, a⟩)
    | _ => none
  | ⟨n+1, env, .call f args⟩ =>
    match sEvals (sev p blank n env) args, nth p.acts f with
    | .ok ss, some a => some [⟨n, sFrame ss [], a⟩]
    | _, _ => none
  | _ => none

theorem join_nil (r : Run) : r.join (.done [] false) = r := by
  cases r <;> simp [Run.join]

theorem runs_map' {α β} (f : β → Run) (g : α → β) (xs : List α) :
    runs f (xs.map g) = runs (fun x => f (g x)) xs := by
  induction xs <;> simp_all [runs]

theorem children_eq {p j js} (h : children p j = some js) (ρ) :
    runs (Job.exec p ρ) js = Job.exec p ρ j := by
  obtain ⟨n, env, a⟩ := j
  cases n with
  | zero => cases a <;> cases h
  | succ n =>
    cases a <;> simp only [children] at h <;> try contradiction
    case arms as =>
      cases h
      rw [runs_map']
      rfl
    case any d a =>
      split at h <;> try contradiction
      rename_i vs eq
      cases h
      have ev := elements_agrees (blank_sat ρ) ((mirror (p := p) (blank_sat ρ) n).ev env d)
      unfold sev at eq
      rw [eq] at ev
      rw [runs_map']
      change _ = Run.after (elements ((interp p n).ev (insts ρ env) d)) _
      rw [show elements ((interp p n).ev (insts ρ env) d) = .ok (insts ρ vs) from ev, insts_map (xs := vs), Run.after, runs_map']
      rfl
    case call f args =>
      split at h <;> try contradiction
      rename_i ss a vals atF
      cases h
      have ev := evals_agrees (es := args) ((mirror (p := p) (blank_sat ρ) n).ev env)
      unfold sev at vals
      rw [vals] at ev
      rw [runs, runs, join_nil]
      change _ = rnCall p (interp p n) (insts ρ env) f args
      unfold rnCall
      rw [show evals _ args = .ok (insts ρ ss) from ev, Run.after, atF]
      change _ = (interp p n).rn (frame (insts ρ ss) (insts ρ [])) a
      rw [frame_insts]
      rfl

def splitJobs (p : Prog) : Nat → Job → List Job
  | 0, j => [j]
  | n+1, j => match children p j with
    | some js => js.flatMap (splitJobs p n)
    | none => [j]

theorem runs_append' {α} (f : α → Run) (xs ys : List α) :
    runs f (xs ++ ys) = (runs f xs).join (runs f ys) := by
  induction xs with
  | nil => rw [List.nil_append, runs]; cases runs f ys <;> simp [Run.join]
  | cons x xs ih =>
    rw [List.cons_append, runs, ih, runs]
    cases f x <;> cases runs f xs <;> cases runs f ys <;> simp [Run.join, List.append_assoc, Bool.or_assoc]

theorem split_eq (p : Prog) (ρ) (n : Nat) (j : Job) :
    runs (Job.exec p ρ) (splitJobs p n j) = Job.exec p ρ j := by
  induction n generalizing j with
  | zero => rw [splitJobs, runs, runs, join_nil]
  | succ n ih =>
    rw [splitJobs]
    split
    · rename_i js h
      rw [← children_eq h ρ]
      clear h
      induction js with
      | nil => rfl
      | cons x xs hx => rw [List.flatMap_cons, runs_append', ih, hx, runs]
    · rw [runs, runs, join_nil]

def jobs (p : Prog) (i : Nat) (s : Sv) :=
  splitJobs p p.acts.length ⟨budget, [s], .call i [.var 0]⟩

theorem jobs_eq (p : Prog) (i : Nat) (s : Sv) (ρ) :
    runs (Job.exec p ρ) (jobs p i s) = run p budget [] (.call i [.lit (s.inst ρ)]) := by
  unfold jobs
  rw [split_eq]
  rfl

def splitIndex : Want → Option Nat
  | .split i | .mark i _ => some i
  | _ => none

/-- Obligations can request a case split only on a cell. The budget is the
number of cells in the shape. Any unresolved or faulting leaf fails. -/
def verify (test : Cube → Sx Bool) : Nat → Cube → Bool
  | 0, c => isTrue (test c)
  | n+1, c =>
    match test c with
    | .ok b => b
    | .need w => match (splitIndex w).bind c.casesOf with
      | some ds => ds.all fun d => verify test n d.2
      | none => false
    | _ => false

theorem verified {test : Cube → Sx Bool} {n c ρ} (sat : Cube.Sat c ρ) (h : verify test n c = true) :
    ∃ d, d.Sat ρ ∧ test d = .ok true := by
  induction n generalizing c with
  | zero => exact ⟨c, sat, isTrue_iff.mp h⟩
  | succ n ih =>
    rw [verify] at h
    split at h <;> try contradiction
    · rename_i b eq
      exact ⟨c, sat, h ▸ eq⟩
    · rename_i i _
      split at h <;> try contradiction
      rename_i ds cases_
      obtain ⟨i, _, cases_⟩ := Option.bind_eq_some_iff.mp cases_
      obtain ⟨d, m⟩ := casesOf_has sat cases_
      exact ih (casesOf_sat sat cases_ m) (List.all_eq_true.mp h _ m)

end F0.V11.QInd
