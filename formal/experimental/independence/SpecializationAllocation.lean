import SpecializationProjection
import SpecializationDerivation

/-! Allocation and declaration do not depend on the selector body.
The compiler builds signatures and pending entries for an arbitrary raw
expression, before any assumption about its typing or its spans. -/
namespace Independence.Body
open Surface Cases Source F0029.Raw.Provider.Controls

set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option cbv.warning false
set_option pp.maxSteps 350
attribute [local cbv_opaque] Std.HashMap.insertIfNew
attribute [local cbv_eval] Independence.lookupNew

def batch (f : Family) (e : Expr) : Batch Bool :=
  ⟨forImpl { generic with items := [item (f.row true) e] }, f.batch.request⟩

def pending (r : Row) (e : Expr) (i : Nat) :=
  entry r e (.def_ i) [("T",r.ret)]

def declared (r : Row) (e : Expr) (s : Check.St) :=
  s.callables.get? r.key = some (.fn [.bool,.bool,r.n,r.x] r.ret) ∧
  s.fnDefs.get? r.key = some (item r e,1) ∧
  Check.Opaque.ofType r.first = .none ∧ Check.Opaque.ofType r.second = .none

def scheduled (f : Family) (e : Expr) (s : Check.St) : List Bool → Prop
  | [] => s.pending = []
  | [a] => s.pending = [pending (f.row a) e 0]
  | [a,b] => s.pending = [pending (f.row a) e 0,pending (f.row b) e 1] ∧
      (f.row a).key ≠ (f.row b).key
  | _ => False

def prepared (f : Family) (e : Expr) (log : Log) (xs : List Bool) : Prop :=
  let b := batch f e
  match b.queue xs with
  | .error _ => False
  | .ok s =>
    let q := {s with typed := log}
    q.pending.length = xs.length ∧
    every (fun a =>
      if (advance xs a).length < checkDepth then
        (b.step q a).map eraseLog = (b.queue (advance xs a)).map eraseLog
      else True) targets ∧
    q.record = true ∧ q.monoTy = {} ∧ q.monoRes = {} ∧ q.monoWant = {} ∧ q.wantAt = {} ∧
      every (fun a => declared (f.row a) e q) xs ∧ scheduled f e q xs

theorem allocation (f : Family) (e : Expr) (log : Log) :
    every (prepared f e log) ([] :: orders) := by
  cases f
  all_goals cbv <;> simp only [eq_self,and_self]

end Independence.Body
