import SpecializationNumbers
import SpecializationLayouts
import SpecializationSequences
import SpecializationSets
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! SI-05. Only source inputs occur in the statements below. In particular,
there is no checker-success hypothesis, trace oracle or translation test. -/
namespace Independence.Cases
open Surface Independence.Source

set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

private theorem cover {xs : List Bool} (nd : xs.Nodup) : xs ∈ [] :: orders := by
  match xs with
  | [] => exact .head _
  | [x] => cases x <;> decide
  | [x,y] => cases x <;> cases y <;> simp_all [orders]
  | x :: y :: z :: _ => cases x <;> cases y <;> cases z <;> simp_all

theorem rowsOfTable {b : Batch Bool} {p : Bool → Profile}
    (h : ∀ log, table b p log) : Rows b p targets :=
  fun _ nd _ _ log => every.get (h log) (cover nd)

theorem inDomain (xs : List Bool) : xs ⊆ targets := by
  intro a _
  cases a <;> decide

theorem fits (xs : List Bool) : Fits xs := by
  have h := cover (spec xs).1
  unfold Fits
  simp only [orders,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h <;> rw [h] <;> decide

theorem Family.table (f : Family) (log : Log) :
    Cases.table f.batch f.profiles log := by
  cases f
  · exact numbersTable log
  · exact layoutsTable log
  · exact sequencesTable log
  · exact setsTable log

theorem Family.rows (f : Family) : Rows f.batch f.profiles targets := rowsOfTable f.table

/-- One pending body per distinct request, regardless of repetition count. -/
theorem Family.resources (f : Family) (xs : List Bool) :
    ∃ s, f.batch.queue xs = .ok s ∧ s.pending.length = (distinct xs).length ∧
      s.pending.length < checkDepth := by
  obtain ⟨s,log,_,run,count⟩ := f.rows.queued (inDomain xs) (fits xs)
  exact ⟨_,run,count,count.symm ▸ (fits xs : (distinct xs).length < checkDepth)⟩

theorem Family.recorded (f : Family) (xs : List Bool) :
    ∃ s, f.batch.check xs = .ok s ∧ ∀ a ∈ xs, (f.row a).profile.Present s :=
  f.rows.recorded (inDomain xs) (fits xs)

variable {xs ys : List Bool} {a : Bool}

theorem Family.code (f : Family) (l : a ∈ xs) (r : a ∈ ys) (fuel : Nat) :
    f.batch.code xs (f.row a).key fuel = f.batch.code ys (f.row a).key fuel :=
  f.rows.stable (inDomain xs) (inDomain ys) (fits xs) (fits ys) l r fuel

theorem Family.unconditional (f : Family) (l : a ∈ xs) (r : a ∈ ys) (fuel : Nat)
    (ρ : TypedTLA.ValEnv) (plug : TypedTLA.Expr → Pipeline.Model) :
    observeCode ρ plug (f.batch.code xs (f.row a).key fuel) =
    observeCode ρ plug (f.batch.code ys (f.row a).key fuel) :=
  congrArg (observeCode ρ plug) (f.code l r fuel)

open Lean Elab Command in
run_cmd do
  for decl in [``Rows.queued, ``Rows.recorded, ``Rows.stable, ``Family.table, ``Family.resources,
               ``Family.recorded, ``Family.code, ``Family.unconditional] do
    let axioms ← collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms for {decl}: {axioms}"

#print axioms Rows.queued
#print axioms Rows.recorded
#print axioms Rows.stable
#print axioms Family.table
#print axioms Family.resources
#print axioms Family.recorded
#print axioms Family.code
#print axioms Family.unconditional

end Independence.Cases
