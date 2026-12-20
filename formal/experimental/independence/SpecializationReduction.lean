import SpecializationSource

/-! The kernel reduces the production passes on source data. Keep the large
mutual recursion's dispatcher equations local, and reduce hash table reads
through proved lookup laws. No compiled evaluator participates in the proof. -/
namespace Independence.Cases
open Surface Independence.Source

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

theorem fnNat (body : Block) :
    Check.fnBlock body .nat = Check.block body (some .nat) := rfl
theorem fnInt (body : Block) :
    Check.fnBlock body .int = Check.block body (some .int) := rfl
theorem fnBool (body : Block) :
    Check.fnBlock body .bool = Check.block body (some .bool) := rfl
theorem fnSeq (body : Block) (t) :
    Check.fnBlock body (.seq t) = Check.block body (some (.seq t)) := rfl
theorem fnSet (body : Block) (t) :
    Check.fnBlock body (.set t) = Check.block body (some (.set t)) := rfl

theorem branchRule (d : Nat) (c a b sp w) :
    Check.exprBodyAt (d+1) (.mk (.if_ c a b) sp) w =
      Check.ifExprAt d (.mk (.if_ c a b) sp) w := by rw [Check.exprBodyAt.eq_def]; rfl

theorem pathRule (d : Nat) (p sp w) :
    Check.exprBodyAt (d+1) (.mk (.path p) sp) w = Check.pathExprAt d p w := by
  rw [Check.exprBodyAt.eq_def]; rfl

theorem boolRule (d : Nat) (b sp w) :
    Check.exprBodyAt (d+1) (.mk (.bool b) sp) w = pure { ty := .bool } := by
  rw [Check.exprBodyAt.eq_def]; rfl

theorem blockRule (d : Nat) (b sp w) :
    Check.exprBodyAt (d+1) (.mk (.block b) sp) w = Check.blockAt d b w := by
  rw [Check.exprBodyAt.eq_def]; rfl

def targets : List Bool := [true,false]

def table (b : Batch Bool) (p : Bool → Profile) (log : Log) :=
  every (fun xs => row b p targets xs log) ([] :: orders)

def Family.profiles (f : Family) (a : Bool) := (f.row a).profile

end Independence.Cases
