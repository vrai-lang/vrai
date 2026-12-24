import TupleMap
import TupleDischarge
import FieldBoundary

namespace TupleProof.FiniteMap.Probe
open SourceSem
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false

def graph : Surface.Graph := fixture% "tcommit.json"
private def loaded := ((F0.loaded graph "three_rms").get (by decide +kernel)).val
private def c := loaded.1
private def input := (initial c loaded.2).get (by decide +kernel)
private def s := input.1
private def prepare := (method? c .action "prepare").get (by decide +kernel)
private def op := (store s c prepare).get (by decide +kernel)

#time theorem init :
    s.labels = ["r1","r2","r3"] ∧ s.cases = ["Working","Prepared","Committed","Aborted"] ∧
    input.2 = [[0,0,0]] ∧ loaded.2 = input.2.map s.row ∧
    s.valid [0,0,0] ∧ preds c (s.row [0,0,0]) = [.verdict .holds] := by
  refine ⟨rfl,rfl,rfl,rfl,⟨rfl,?_⟩,rfl⟩
  change ∀ z ∈ ([0,0,0] : Row), 0 ≤ z ∧ z < (4 : Int)
  simp

#time theorem prepare_bridge : op.bridge s c prepare := by
  change All 3 fun xs => ∀ i ∈ [0,1,2], _
  simp only [All,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  intros
  repeat' first | rfl | constructor

theorem prepare_sound {xs} (valid : s.valid xs) {i} (hi : i < s.labels.length) :
    let next := op.result s i xs
    s.valid next ∧ sourceParts c prepare (s.row xs) (.atom s.domain i) =
      .ok (.bool (decide (s.cell (atI xs i) = Val.ctor s.variant op.before .nil)),s.row next) :=
  Store.sound prepare_bridge rfl (by decide +kernel) valid hi

theorem invalid :
    s.get [0,0,0] (.atom s.domain 3) = none ∧
    s.put [0,0,0] (.atom "Other" 0) (s.cell 1) = none ∧
    s.put [0,0,0] (.atom s.domain 1) (s.cell 4) = none ∧
    s.encode (s.row [0,0]) = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem broken_update : ¬ ({op with after := 3} : Store).bridge s c prepare := by
  intro h
  have wrong := (All.use h (xs := [0,0,0]) rfl 1 (by decide +kernel)).2
  have bad : sourceParts c prepare (s.row [0,0,0]) (.atom s.domain 1) =
      .ok (.bool true,s.row [0,1,0]) := rfl
  rw [bad] at wrong
  change Res.ok (Val.bool true,s.row [0,1,0]) = .ok (.bool true,s.row [0,3,0]) at wrong
  exact (by decide +kernel : s.row [0,1,0] ≠ s.row [0,3,0]) (Prod.mk.inj (Res.ok.inj wrong)).2

-- Predicate sensitivity only. This is not a reachable counterexample.
theorem inconsistent : preds c (s.row [3,0,2]) = [.verdict .fails] := rfl

-- The scalar path stops at schema. Even after the map prefix succeeds,
-- neither the requested predicate nor the outer action fits the tuple IR.
#time theorem boundary :
    TupleProof.schema c.frame = none ∧
    TupleProof.read graph "three_rms" = none ∧
    initial c loaded.2 = some input ∧
    (∀ l, requests l c = none) ∧
    (∀ l, rule l c (blockParts c.frame.next.body).2 = none) := by
  exact ⟨rfl,rfl,rfl,fun _ => rfl,fun _ => rfl⟩

example : True := by
  fail_if_success
    have : Safe graph "three_rms" := by prove_tuple
  trivial

end TupleProof.FiniteMap.Probe
