import DerivedCalls
namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 1300000
set_option Elab.async false


attribute [local irreducible] Act BlockAct Family.Decl.Term Arms

macro "synthArm " r:ident : tactic => `(tactic| (
  apply Subtype.mk
  repeat' first
    | apply chooseActor (reenter $r rfl rfl) (by kernel_rfl)
    | apply callActor (reenter $r rfl rfl)
    | apply callGlobal (reenter $r rfl rfl)
    | readLeaf
  all_goals synthTerm $r
  all_goals try readLeaf
))

open Lean Elab Command in
elab "deriveBranches" : command => do
  let mut proof ← `(Arms.nil)
  let n := mkIdent `n
  let s := mkIdent `s
  let r := mkIdent `r
  for i in (List.range branches.length).reverse do
    let idx := Syntax.mkNumLit (toString i)
    let name := mkIdent (Name.mkSimple s!"derivedBranch{i}")
    elabCommand (← `(noncomputable def $name ($n : Nat) ($s : Check.St)
        ($r : Ready (stepCx $s) (labels $n)) :
        {u : Step // Act (stepCx $s) 997 (branches[$idx]'(by decide +kernel)) u} := by
      synthArm $r))
    proof ← `(Arms.cons (($name $n $s $r).property) $proof)
  let result := mkIdent `derivedStep
  elabCommand (← `(noncomputable def $result ($n : Nat) ($s : Check.St)
      ($r : Ready (stepCx $s) (labels $n)) :
      {u : Step // stepActOf $s stateShape route.next SelfEnv true = .ok u} := by
    apply Subtype.mk
    apply step_body nextHeader.2 (by kernel_rfl)
    exact tail_block (many_arms $proof)))

deriveBranches

#print axioms derivedStep
run_cmd audit ``derivedStep
end F0029.Induction.Run
