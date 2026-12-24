import SpecializationExecution

namespace Independence.Body
open Surface Cases
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
set_option cbv.warning false
set_option pp.maxSteps 260

variable {s t u : Check.St} {p q : Check.Pending}

attribute [local cbv_opaque] Check.collect

theorem finishZero (s : Check.St) :
    Batch.finish {s with pending := []} = .ok {s with pending := []} := by cbv

theorem finishOne
    (first : (lower p).run {s with pending := []} = .ok (none,t)) (empty : t.pending = []) :
    Batch.finish {s with pending := [p]} = .ok t := by
  have reset : t = {t with pending := []} := by rw [← empty]
  rw [reset] at first ⊢
  unfold StateT.run lower at first
  cbv
  erw [first]
  cbv

theorem finishTwo
    (first : (lower p).run {s with pending := [q]} = .ok (none,t)) (rest : t.pending = [q])
    (second : (lower q).run {t with pending := []} = .ok (none,u)) (empty : u.pending = []) :
    Batch.finish {s with pending := [p,q]} = .ok u := by
  have reset : t = {t with pending := [q]} := by rw [← rest]
  have done : u = {u with pending := []} := by rw [← empty]
  rw [reset] at first
  rw [done] at second ⊢
  unfold StateT.run lower at first second
  cbv
  erw [first]
  cbv
  erw [second]
  cbv

end Independence.Body
