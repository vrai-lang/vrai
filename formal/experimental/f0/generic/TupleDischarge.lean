import TupleProof

namespace TupleProof
open SourceSem

theorem fromRead (g : Surface.Graph) (m : String) (i : Option (List Test))
    (ready : (F0.loaded g m).isSome) (hit : (read g m i).isSome)
    (d : Bridge ((F0.loaded g m).get ready).val.1 ((F0.loaded g m).get ready).val.2
      ((read g m i).get hit)) (o : Obligations ((read g m i).get hit)) : Safe g m :=
  establish ((F0.loaded g m).get ready).property d o

private theorem int_choice (b : Bool) (a c : Int) :
    (if b then Val.int a else Val.int c) = Val.int (if b then a else c) := by
  cases b <;> rfl

macro "tuple_stores" : tactic =>
  `(tactic| (
    simp only [Actions.rules,List.forall_mem_cons,List.not_mem_nil,Rule.stores,
      Batch.items,false_implies,forall_const,implies_true,and_true]
    repeat' first | rfl | constructor | trivial
    all_goals
      simp only [Update.stores,Update.emit,mapM',Write.output,int_choice]
      rfl))

macro "tuple_bridge" : tactic =>
  `(tactic| (
    normalize_program
    refine ⟨rfl,rfl,rfl,?_⟩
    simp only [List.length_cons,List.length_nil,All]
    intros
    refine ⟨rfl,rfl,?_⟩
    tuple_stores))

private theorem both_ok (a b : Res Val) :
    both a b = .ok (.bool true) ↔ a = .ok (.bool true) ∧ b = .ok (.bool true) := by
  cases a with
  | ok x =>
    cases x <;> try exact iff_of_false (by intro h; cases h) (by simp)
    rename_i v
    cases v
    · exact iff_of_false (by intro h; cases h) (by simp)
    cases b with
    | ok y => cases y <;> simp [both,Bind.bind,Res.bind,boolOf,pure]
    | fault | gap => simp [both,Bind.bind,Res.bind,boolOf,pure]
  | fault | gap => simp [both,Bind.bind,Res.bind,boolOf,pure]

private theorem pred_ok (v : Res Val) :
    predOf v = .verdict .holds ↔ v = .ok (.bool true) := by
  cases v with
  | ok x =>
    cases x <;> try simp [predOf]
    rename_i b
    cases b <;> simp
  | fault | gap => simp [predOf]

private theorem sum_ok (a b k : Int) :
    (do let v ← add a b; pure (.bool (decide (v = Val.int k)))) = Res.ok (Val.bool true) ↔
    F0.defined (a+b) ∧ a+b = k := by
  by_cases h : inRange (a+b) = true
  · have ok : F0.defined (a+b) := by simpa [F0.defined,inRange] using h
    simp [add,checked,h,ok,Bind.bind,Res.bind,pure]
  · have bad : ¬F0.defined (a+b) := by simpa [F0.defined,inRange] using h
    simp [add,checked,h,bad,Bind.bind,Res.bind]

macro "tuple_simp" : tactic =>
  `(tactic| simp [All,Program.inv,Program.defined,Program.outputs,Actions.rules,Rule.outputs,
    Rule.choose,Batch.items,Guard.test,Operand.value,Update.result,Write.valid,Write.value,atI,
    validAtoms,checks,Test.observe,Test.eval,pred_ok,both_ok,sum_ok,F0.defined,minI64,maxI64,
    Int.negSucc_eq,Int.ofNat_eq_natCast,ne_eq] at *)

macro "tuple_arith" : tactic =>
  `(tactic| (
    simp only [List.length_cons,List.length_nil,All,Program.defined,Program.outputs,
      Actions.rules,List.flatMap_cons,List.flatMap_nil,List.forall_mem_cons,Rule.outputs,Rule.choose]
    repeat' (intro x; guard_hyp x : Int)
    repeat' split at *
    all_goals try simp only [Batch.items,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.forall_mem_cons]
    all_goals tuple_simp
    all_goals omega))

macro "prove_tuple_with " i:term : tactic =>
  `(tactic| (apply fromRead _ _ $i (by decide +kernel) (by decide +kernel)
             · tuple_bridge
             · normalize_program
               constructor <;> tuple_arith))

macro "prove_tuple" : tactic => `(tactic| prove_tuple_with none)

end TupleProof
