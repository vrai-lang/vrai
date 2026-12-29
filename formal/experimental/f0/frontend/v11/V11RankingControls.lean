import RankingStatementV11
import V11Cert
import CanonicalQuote

/- Kernel controls. Run from the directory containing surface_ast_dump output for
ci/language_pairs/last/rank.spock (rank.json), controls/ranking_eventually.spock (two.json)
../v11_rank/controls/countdown.spock (countdown.json) and spock/specs/ewd998.spock (ewd.json). -/

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0

namespace RankingControls
open F0.V11 SourceStatementV11 RankingStatementV11.Eventually

deriving instance Lean.ToExpr for RankEntry
deriving instance Lean.ToExpr for Rankings
deriving instance Lean.ToExpr for RankSource
deriving instance Lean.ToExpr for Ranked

open Lean in
elab "eventual% " path:str model:str : term => do
  match RankingStatementV11.Eventually.read (← graphFile path.getString) model.getString 0 with
  | .ok pair => return toExpr pair
  | .error (.admission why) => throwError why
  | .error _ => throwError "cannot compile the selected rank"

def original : Surface.Graph := inputGraph% "rank.json"
def named : Rankings × Ranked := eventual% "rank.json" "ranked_ok"

theorem named_source :
    RankingStatementV11.Eventually.read original "ranked_ok" 0 = .ok (named.1, named.2) ∧
    named.2.source = ⟨0, "finishes", "", "done", "distance", "advance"⟩ :=
  ⟨kernel_rfl%, kernel_rfl%⟩

-- The original reader still distinguishes the two temporal operators.
example : rankedOf original "ranked_ok" 0 = .error (.admission "property body") := kernel_rfl%

def countdown : Surface.Graph := inputGraph% "countdown.json"
example : RankingStatementV11.Eventually.read countdown "finishes" 0 = .error (.admission "property body") :=
  kernel_rfl%
example : rankedOf countdown "wrong_helper" 0 = .error (.admission "helper") := kernel_rfl%
example : rankedOf countdown "strong" 0 = .error (.admission "fairness") := kernel_rfl%
example : rankedOf countdown "levels" 0 = .error (.admission "levels") := kernel_rfl%
example : rankedOf countdown "finishes" 1 = .error (.admission "no such ranking") := kernel_rfl%

def ewd : Surface.Graph := inputGraph% "ewd.json"

-- Neither reader may select the spec's ranking to prove the model's property.
example : rankedOf ewd "small_live" 0 = .error (.admission "target") := kernel_rfl%
example : RankingStatementV11.Eventually.read ewd "small_live" 0 = .error (.admission "target") := kernel_rfl%

def remaining : Option (List SourceDraft.Setting) := do
  let (plan, _) ← (prepare ewd "small_live").toOption
  let (rs, chosen) ← (rankedOf ewd "small_live" 1).toOption
  return RankingStatementV11.uncovered plan rs chosen.source

theorem siblings : remaining = some [("inductive", 8), ("refines", 12), ("rankings", 13)] := kernel_rfl%

def graph : Surface.Graph := inputGraph% "two.json"
def c : Context := ⟨program% "two.json" "decreasing", []⟩
def goodRank : Rankings × Ranked := eventual% "two.json" "decreasing"
def flatRank : Rankings × Ranked := eventual% "two.json" "constant"
abbrev r := goodRank.2
abbrev flat := flatRank.2
def scope : SourceDraft.Scope := .Projected ("fairness", 3) [("properties", 4), ("rankings", 5)]
def state (n : Int) : V := .con 0 [.int n]

theorem initial : c.base.starts = [state 0] := kernel_rfl%
theorem zero : c.base.edges (state 0) = [state 1, state 0] := kernel_rfl%
theorem one : c.base.edges (state 1) = [state 2, state 1] := kernel_rfl%
theorem two : c.base.edges (state 2) = [state 2] := kernel_rfl%

theorem finite {v} (h : c.Within v) : v = state 0 ∨ v = state 1 ∨ v = state 2 := by
  induction h with
  | start start _ => exact .inl (by simpa [initial] using start)
  | step _ edge _ ih =>
    rcases ih with rfl | rfl | rfl <;> simp only [zero, one, two, List.mem_cons, List.not_mem_nil] at edge <;>
      grind

def states : Tree := .node (.node .leaf (state 0) .leaf) (state 1) (.node .leaf (state 2) .leaf)

theorem safe_states : c.Safe :=
  closed_safe (p := c.base) (all := states) kernel_rfl% (show clean c.base states states = true from kernel_rfl%)

theorem bound_decreasing : RankingStatementV11.Eventually.Bound graph "decreasing" scope []
    (pendingOf graph "decreasing") goodRank.1 r c := by
  have load : readC graph "decreasing" = .ok c := kernel_rfl%
  exact ⟨(by intro h; cases h),
    claim (out := .safe) (coverage := c.base.scope) kernel_rfl% ⟨c, ⟨load, rfl⟩, safe_states⟩,
    load, kernel_rfl%, fun _ _ => kernel_rfl%⟩

theorem bound_constant : RankingStatementV11.Eventually.Bound graph "constant" scope []
    (pendingOf graph "constant") flatRank.1 flat c := by
  have load : readC graph "constant" = .ok c := kernel_rfl%
  exact ⟨(by intro h; cases h),
    claim (out := .safe) (coverage := c.base.scope) kernel_rfl% ⟨c, ⟨load, rfl⟩, safe_states⟩,
    load, kernel_rfl%, fun _ _ => kernel_rfl%⟩

theorem done : r.says r.to_ (state 2) = .ok true := kernel_rfl%

theorem waiting {v} (h : c.Within v) (w : r.Waits v) : v = state 0 ∨ v = state 1 := by
  rcases finite h with a | b | rfl
  · exact .inl a
  · exact .inr b
  · cases done.symm.trans w.2

theorem advance0 : r.after c (state 0) = .ok [state 1] := kernel_rfl%
theorem advance1 : r.after c (state 1) = .ok [state 2] := kernel_rfl%
theorem advance2 : r.after c (state 2) = .ok [] := kernel_rfl%

theorem obligations : r.Owes c where
  answers v inside := by
    rcases finite inside with rfl | rfl | rfl
    · exact ⟨true, false, kernel_rfl%, kernel_rfl%⟩
    · exact ⟨true, false, kernel_rfl%, kernel_rfl%⟩
    · exact ⟨true, true, kernel_rfl%, done⟩
  runs v inside := by
    rcases finite inside with rfl | rfl | rfl
    · exact ⟨_, advance0⟩
    · exact ⟨_, advance1⟩
    · exact ⟨_, advance2⟩
  natural v inside waits := by
    rcases waiting inside waits with rfl | rfl
    · exact ⟨2, kernel_rfl%, by decide⟩
    · exact ⟨1, kernel_rfl%, by decide⟩
  node v inside waits := by
    rcases waiting inside waits with rfl | rfl
    · exact ⟨state 1, ⟨by decide, _, advance0, .head _⟩, rfl⟩
    · exact ⟨state 2, ⟨by decide, _, advance1, .head _⟩, rfl⟩
  edge v w inside step a b := by
    have dest := Context.Within.step inside step.1 step.2
    have raw := step.1
    rcases waiting inside a with rfl | rfl <;> rcases waiting dest b with rfl | rfl
    · exact ⟨2, 2, kernel_rfl%, kernel_rfl%, by decide, fun h => absurd rfl h.1.1⟩
    · exact ⟨2, 1, kernel_rfl%, kernel_rfl%, by decide, fun _ => by decide⟩
    · rw [one] at raw
      exact absurd raw (by decide)
    · exact ⟨1, 1, kernel_rfl%, kernel_rfl%, by decide, fun h => absurd rfl h.1.1⟩
  stay _ _ _ _ _ := .inl kernel_rfl%
  sub v w inside move := by
    obtain ⟨_, ws, h, mem⟩ := move
    rcases finite inside with rfl | rfl | rfl
    · cases advance0.symm.trans h
      rw [zero]
      simp only [List.mem_singleton] at mem
      rw [mem]; exact .head _
    · cases advance1.symm.trans h
      rw [one]
      simp only [List.mem_singleton] at mem
      rw [mem]; exact .head _
    · cases advance2.symm.trans h
      cases mem
  agree _ _ := fun ⟨w, move⟩ => ⟨w, move, rfl⟩

theorem positive : Certified graph "decreasing" scope [] (pendingOf graph "decreasing") goodRank.1 r c :=
  certify bound_decreasing obligations

theorem negative : Failed graph "constant" scope [] (pendingOf graph "constant") flatRank.1 flat c
    (state 0) (state 1) := by
  have start : c.Within (state 0) := .start (by rw [initial]; exact .head _) rfl
  exact ⟨bound_constant, checkEdge_sound start kernel_rfl%⟩

-- Change the edge to a shortcut, a stutter, or the real step into the goal.
theorem substituted : checkEdge flat c (state 1) (state 0) = false := kernel_rfl%
example : checkEdge flat c (state 0) (state 2) = false := kernel_rfl%
example : checkEdge flat c (state 0) (state 0) = false := kernel_rfl%
example : checkEdge flat c (state 1) (state 2) = false := kernel_rfl%
example : checkEdge r c (state 0) (state 1) = false := kernel_rfl%

-- Both endpoints wait and advance actually takes this step, but no run starts below zero.
theorem unreachable : checkEdge flat c (state (-1)) (state 0) = true ∧
    ¬ FailedDecrease flat c (state (-1)) (state 0) := by
  refine ⟨kernel_rfl%, fun bad => ?_⟩
  exact absurd (finite bad.reachable) (by decide)

theorem still_live : ¬ flat.Owes c ∧ Property flat c := by
  refine ⟨negative.witness.not_owes, ?_⟩
  intro σ b fair
  obtain ⟨n, le, hit⟩ := positive.holds.leads σ b fair 0 (bound_decreasing.region _ (b.within 0))
  refine ⟨n, le, ?_⟩
  have same : flat.says flat.to_ (σ n) = r.says r.to_ (σ n) := by
    rcases finite (b.within n) with e | e | e <;> rw [e] <;> exact kernel_rfl%
  exact same.trans hit

-- A hit only at time zero separates the two formulae.
theorem transient :
    let σ := fun n : Nat => state n
    let P := fun goal v => goal = false ∨ v = state 0
    (Form.eventually (.atom true)).Sat P σ 0 ∧ ¬ (Form.leadsTo (.atom false) (.atom true)).Sat P σ 0 := by
  intro σ P
  refine ⟨⟨0, Nat.le_refl _, Or.inr rfl⟩, fun leads => ?_⟩
  obtain ⟨n, later, hit⟩ := leads 1 (Nat.zero_le _) (Or.inl rfl)
  change true = false ∨ state n = state 0 at hit
  simp [state] at hit
  omega

#print axioms named_source
#print axioms siblings
#print axioms of_leads
#print axioms positive
#print axioms negative
#print axioms substituted
#print axioms unreachable
#print axioms still_live
#print axioms transient

end RankingControls
