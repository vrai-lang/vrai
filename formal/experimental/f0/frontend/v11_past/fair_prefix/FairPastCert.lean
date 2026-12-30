import FairPastStatementV11
import V11PastPrefix
import V11PastCert
import V11FairRefineCert

/-! Finite replay for the experimental fair past statement. -/

namespace FairPastStatementV11
open F0.V11

def complete (x : Input) (all : Tree) : Bool :=
  x.context.refined.steps.context.constraints.isEmpty &&
  x.context.base.starts.all all.has && clean x.context.base all all &&
  all.every x.context.refined.steps.heldAt && opensAll x.context.refined &&
  all.every (goodR x.context.refined all) &&
  all.every x.property.answered && all.every x.context.fairness.answered

theorem complete_sound {x all} (h : complete x all = true) :
    Checked x ∧ ∀ v, Reached x.context.base v → all.Mem v := by
  simp only [complete, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨free, starts⟩, body⟩, held⟩, opens⟩, maps⟩, atoms⟩, actions⟩ := h
  have covered := reached_mem starts body
  have within := inside (c := x.context.refined.steps.context) starts body
  refine ⟨⟨⟨⟨?_, StepContext.holds_tree within held⟩,
    holds_tree within opens maps⟩, fun v r => ?_⟩, covered⟩
  · unfold Context.Safe
    rw [List.isEmpty_iff.mp free]
    exact closed_safe starts body
  · exact ⟨JudgedP.answered_iff.mp (Tree.every_mem atoms (covered v r)),
      Fairness.answered_iff.mp (Tree.every_mem actions (covered v r))⟩

def positive (x : Input) (all : Tree) (ways : Map Way) (hs : Histories) : Bool :=
  complete x all && closes x.context all ways && recalls x.context.base x.property.reads x.root hs

theorem history_iff (x : Input) (σ : Nat → V) (n : Nat) :
    (x.root.memo x.property.reads σ n).now = true ↔ x.atIndex σ n :=
  memo_sat (fun _ _ => JudgedP.reads_iff) x.root n

theorem positive_sound {g m x all ways hs} (bound : readFair g m = some x)
    (ok : positive x all ways hs = true) : Claim g m x.request .holds := by
  simp only [positive, Bool.and_eq_true] at ok
  obtain ⟨⟨graph, closed⟩, histories⟩ := ok
  obtain ⟨checks, covered⟩ := complete_sound graph
  have holds : Holds x :=
    ⟨fun v r => closes_sound closed v (covered v r),
     fun σ b _ n => (history_iff x σ n).mp (recalls_sound histories b n)⟩
  exact ⟨x, bound, rfl, checks, holds⟩

/-- The lasso includes the whole prefix. Check its closing edge exactly like
any other step. The prefix need not contain the loop entry. -/
def replay (x : Input) (tr : List V) (n : Nat) (l : Loop V) : Bool :=
  decide (tr.length = n + 1) && decide (tr = (List.range (n + 1)).map l.run) &&
  x.context.fairly l && (PastContext.mk x.context [x.property]).refutes x.property l ⟨n, 0⟩ &&
  (List.range n).all (fun i => (x.root.memo x.property.reads l.run i).now) &&
  !(x.root.memo x.property.reads l.run n).now

def negative (x : Input) (all : Tree) (tr : List V) (n : Nat) (l : Loop V) : Bool :=
  complete x all && replay x tr n l

theorem negative_sound {g m x all tr n l} (bound : readFair g m = some x)
    (ok : negative x all tr n l = true) : Claim g m x.request (.refuted tr n l) := by
  simp only [negative, replay, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ok
  obtain ⟨graph, ⟨⟨⟨⟨⟨_, trace⟩, fair⟩, valid⟩, earlier⟩, bad⟩⟩ := ok
  have checks := (complete_sound graph).1
  have v := PastContext.refutes_sound valid
  have refutation : Refutes x tr n l :=
    ⟨trace, v.behaves, v.clean, v.opens, v.quiet, v.refines,
     fun i => checks.answers _ (Program.Behaves.reached v.behaves i),
     (TemporalContext.fairly_sound fair).2,
     fun i lt => (history_iff x l.run i).mp (List.all_eq_true.mp earlier i (List.mem_range.mpr lt)),
     fun sat => Bool.noConfusion (bad.symm.trans ((history_iff x l.run n).mpr sat))⟩
  exact ⟨x, bound, rfl, checks, refutation⟩

/-- Cut the checked lasso at the ordinary failure. Replacing its front by
the supplied trace preserves every position and leaves a fair suffix.
No state after n needs to be present in ordinary JSON. -/
theorem Refutes.splice_at {x tr n l} (h : Refutes x tr n l) {σ : Nat → V}
    (front : tr = (List.range (n + 1)).map σ) :
    let τ := fun i => l.run (n + i)
    splice σ τ n = l.run ∧ x.context.base.Runs τ ∧ x.context.fairness.Fair τ ∧
    (∀ i, i < n → x.atIndex σ i) ∧ ¬ x.atIndex σ n := by
  dsimp only
  have same : ∀ i, i ≤ n → l.run i = σ i := by
    intro i le
    exact List.map_inj_left.mp (h.exactTrace.symm.trans front) i (List.mem_range.mpr (Nat.lt_succ_of_le le))
  have suffix (i : Nat) : l.run (n + i) = (fun j => l.run (n + j)) i := rfl
  refine ⟨?_, fun i => h.behaves.2 (n + i), (Fairness.fair_shift (σ := l.run) (τ := fun i => l.run (n + i)) (n := n) suffix).mp h.fair, ?_, ?_⟩
  · funext i
    unfold splice
    split
    · exact (same i (by omega)).symm
    · change l.run (n + (i - n)) = l.run i
      rw [Nat.add_sub_of_le (by omega : n ≤ i)]
  · intro i lt
    exact (x.root.sat_prefix (P := fun k v => x.property.truth k v = .ok true)
      (n := i) (fun j le => same j (by omega))).mp (h.first i lt)
  · exact fun sat => h.fails ((x.root.sat_prefix
      (P := fun k v => x.property.truth k v = .ok true) same).mpr sat)

end FairPastStatementV11
