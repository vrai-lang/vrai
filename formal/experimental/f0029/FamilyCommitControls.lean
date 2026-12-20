import FamilyCommitSafe

namespace F0029.Induction.Run
open Machine Family.Decl TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

namespace Control

def workingVal := Val.inl (.bool false)

theorem initialOutcomes (n : Nat) (pos : 0 < n) :
    evalActionM Surface.elabCfg (fun _ => none) (initialAction n).a =
      ([.map (Parametric.initialMap n workingVal)],false) := by
  rw [initialAgreement n pos,← Parametric.tabulate_eq]
  unfold Source.initial
  rw [instanceSize]
  kernel_rfl

#print axioms initialOutcomes
run_cmd audit ``initialOutcomes

def p := Val.inr (.inl (.bool false))
def c := Val.inr (.inr (.inl (.bool false)))
def a := Val.inr (.inr (.inr (.bool false)))
def two (x y : Val) := Val.map [(.atom 0,x),(.atom 1,y)]
def start := two workingVal workingVal
def first := two p workingVal
def both := two p p
def oneCommit := two c p
def bad := two c a

/-- The change in induction_control.parametric_control, at the translated
action boundary. Keep the local eligibility test and drop only the universal guard. -/
def unguarded :=
  Surface.Tr.Ta.req eligible (Surface.Tr.Ta.ret ((saving decideSelf decideParam aborted).cast mapState))

def mutantStep : Surface.Tr.Ta .empty (Model.selfTy stateShape) stateShape :=
  Surface.Tr.Ta.oneOf actorVar (actorSet 2)
    (Surface.Tr.Ta.any [Surface.Tr.Ta.letAct prepVar (variableAt boundActor) prepAction,
      Surface.Tr.Ta.letAct decideVar (variableAt boundActor)
        (Surface.Tr.Ta.any [commitAction 2,unguarded])])

theorem rejectUnguarded :
    Family.Template.checkAction machineCfg ["self",domainVar] stepSource
      (Family.Template.abstrA domainVar (domainAt 2) mutantStep.a) = false := by
  decide +kernel

#print axioms rejectUnguarded
run_cmd audit ``rejectUnguarded

def mutant := {familyModel 2 with next := mutantStep.a}

def outcomes (m : Model) (v : Val) := m.evA (Model.env v) m.next

theorem exactDifference :
    outcomes (familyModel 2) oneCommit = ([two c c],false) ∧
    outcomes mutant oneCommit = ([two c c,bad],false) ∧
    (familyModel 2).ev (Model.env bad) (goalTm 2).e = .ok (.bool false) :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem twoStart : mutant.Init start := by
  change start ∈ (evalActionM Surface.elabCfg (fun _ => none) (initialAction 2).a).1
  rw [initialOutcomes 2 (by decide)]
  exact List.Mem.head _

theorem mutantUnsafe : ¬ Safe mutant := by
  intro safe
  have e₁ : mutant.Next start first := by
    change first ∈ (outcomes mutant start).1
    rw [show outcomes mutant start =
      ([first,two a workingVal,two workingVal p,two workingVal a],false) by kernel_rfl]
    exact .head _
  have e₂ : mutant.Next first both := by
    change both ∈ (outcomes mutant first).1
    rw [show outcomes mutant first = ([two a workingVal,both,two p a],false) by kernel_rfl]
    exact .tail _ (.head _)
  have e₃ : mutant.Next both oneCommit := by
    change oneCommit ∈ (outcomes mutant both).1
    rw [show outcomes mutant both = ([oneCommit,two a p,two p c,two p a],false) by kernel_rfl]
    exact .head _
  have e₄ : mutant.Next oneCommit bad := by
    change bad ∈ (outcomes mutant oneCommit).1
    rw [exactDifference.2.1]
    exact .tail _ (.head _)
  have path : Reachable mutant.Init mutant.Next bad :=
    .step (.step (.step (.step (.init twoStart) (.inl e₁)) (.inl e₂)) (.inl e₃)) (.inl e₄)
  have ok := (safe.2 bad path).2.1 (goalTm 2).e (.head _)
  change (familyModel 2).ev (Model.env bad) (goalTm 2).e = .ok (.bool true) at ok
  rw [exactDifference.2.2] at ok
  contradiction

/-- A candidate can survive alongside an error. Neither may be dropped. -/
theorem partialMap :
    let v := Val.map [(.atom 0,workingVal)]
    outcomes (familyModel 2) v = ([.map [(.atom 0,p)]],true) ∧
    (familyModel 2).ev (Model.env v) (goalTm 2).e = .err :=
  ⟨by kernel_rfl,by kernel_rfl⟩

def forced := {familyModel 1 with deadlock := true}
def single (v : Val) := Val.map [(.atom 0,v)]

/-- A reachable terminal state makes the exported policy consequential. -/
theorem forcedUnsafe :
    outcomes (familyModel 1) (single c) = ([],false) ∧ ¬ Safe forced := by
  have terminal : outcomes (familyModel 1) (single c) = ([],false) := by kernel_rfl
  refine ⟨terminal,fun safe => ?_⟩
  have init : forced.Init (single workingVal) := by
    change single workingVal ∈ (evalActionM Surface.elabCfg (fun _ => none) (initialAction 1).a).1
    rw [initialOutcomes 1 (by decide)]
    exact .head _
  have prepare : forced.Next (single workingVal) (single p) := by
    change single p ∈ (outcomes forced (single workingVal)).1
    rw [show outcomes forced (single workingVal) = ([single p,single a],false) by kernel_rfl]
    exact .head _
  have commit : forced.Next (single p) (single c) := by
    change single c ∈ (outcomes forced (single p)).1
    rw [show outcomes forced (single p) = ([single c,single a],false) by kernel_rfl]
    exact .head _
  have path : Reachable forced.Init forced.Next (single c) :=
    .step (.step (.init init) (.inl prepare)) (.inl commit)
  exact (safe.2 _ path).2.2 rfl (congrArg Prod.fst terminal)

end Control

#print axioms Control.exactDifference
run_cmd audit ``Control.exactDifference
#print axioms Control.mutantUnsafe
run_cmd audit ``Control.mutantUnsafe
#print axioms Control.partialMap
run_cmd audit ``Control.partialMap
#print axioms Control.forcedUnsafe
run_cmd audit ``Control.forcedUnsafe
end F0029.Induction.Run
