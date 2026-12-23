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
  `(tactic| simp only [All,Program.inv,Program.defined,Program.outputs,Actions.rules,Rule.outputs,
    Rule.choose,Batch.items,Guard.test,Operand.value,Update.result,Write.valid,Write.value,atI,
    validAtoms,checks,Test.observe,Test.eval,pred_ok,both_ok,sum_ok,F0.defined,minI64,maxI64,
    Int.negSucc_eq,Int.ofNat_eq_natCast,ne_eq,
    List.length_cons,List.length_nil,List.forall_mem_cons,List.not_mem_nil,List.mem_cons,
    List.mem_nil_iff,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
    List.cons_append,List.nil_append,List.all_cons,List.all_nil,List.all_eq_true,
    List.getElem_cons_zero,List.getElem_cons_succ,List.getElem?_cons_zero,
    List.getElem?_cons_succ,List.getElem?_nil,List.cons_ne_nil,List.cons_ne_self,
    getElem?_pos,Option.getD_some,Option.getD_none,id_eq,Prod.forall,Prod.mk.injEq,
    Bool.and_eq_true,Bool.and_eq_false_imp,Bool.or_eq_true,Bool.not_eq_true',
    Bool.not_eq_eq_eq_not,Bool.false_eq,Bool.false_eq_true,Bool.true_eq_false,
    Bool.forall_bool,Bool.and_self,Bool.and_true,Bool.true_and,Bool.and_false,Bool.false_and,
    Bool.or_true,Bool.true_or,Bool.or_false,Bool.false_or,Bool.not_true,Bool.not_false,
    Bool.decide_or,decide_eq_true_eq,decide_eq_false_iff_not,decide_not,decide_true,decide_false,
    ↓reduceIte,ite_true,ite_false,ite_not,ite_true_left,ite_eq_left_iff,ite_eq_right_iff,
    and_imp,and_self,and_self_left,and_true,true_and,and_false,false_and,
    or_true,true_or,or_false,false_or,or_self,
    not_true_eq_false,not_false_eq_true,not_and,not_or,not_imp,Decidable.not_not,
    forall_const,forall_eq,forall_eq_or_imp,implies_true,false_implies,imp_false,imp_self,
    eq_self,reduceCtorEq,SourceSem.Val.int.injEq,SourceSem.Val.bool.injEq,
    SourceSem.Res.ok.injEq,SourceSem.Pred.verdict.injEq,
    Int.reduceNeg,Int.reduceAdd,Int.reduceSub,Int.reduceMul,Int.reduceMod,Int.reduceEq,
    Int.reduceLE,Int.reduceLT,Int.add_zero,Int.sub_nonneg,Int.neg_ofNat_le_ofNat,
    Int.zero_le_ofNat,Int.cast_ofNat_Int,Int.not_le,Int.not_lt,Int.ofNat_zero,Int.ofNat_one,
    Nat.reduceAdd,Nat.reduceSub,Nat.reduceLT,Nat.zero_add,Nat.zero_lt_succ,Nat.lt_add_one,
    Std.le_refl,ge_iff_le,gt_iff_lt] at *)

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
