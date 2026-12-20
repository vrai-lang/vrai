import FamilyEffect

namespace F0029.Induction.Run
open Family.Decl Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option Elab.async false

theorem initialReady (n : Nat) (pos : 0 < n) :
    ∃ last, Routed n last ∧
      Surface.Tr.stepActOf (resultAt (labels n) last) stateShape route.init (fun _ => none) false =
        .ok (initialAction n) ∧
      evalActionM Surface.elabCfg (fun _ => none) (initialAction n).a =
        (instanceAtSize n pos).source.initial ∧
      (instanceAtSize n pos).source.initial = ([starting n],false) := by
  obtain ⟨last,run,start⟩ := startTranslated n pos
  exact ⟨last,run,start,initialAgreement n pos,(initialAgreement n pos).symm.trans (initialOutcomes n)⟩

#print axioms initialReady
run_cmd audit ``initialReady

theorem actionShape (n : Nat) :
    (translatedAction n).a =
      .oneOf actorVar (Machine.atoms (List.range n)) translatedTail.a := by
  exact congrArg (fun d => Action.oneOf actorVar d translatedTail.a)
    (actor_elements (Φ := .empty) (Γ := Model.selfTy stateShape) (List.range n))

theorem workerOrder (n : Nat) (v : Val) :
    evalActionM Surface.elabCfg (Model.env v) (translatedAction n).a =
      collect (workerResult v) (sortVals (Parametric.atoms n)) := by
  rw [actionShape,evalActionM]
  change (match evalM machineCfg .empty (Model.env v) (Machine.atoms (List.range n)) with
    | .ok (.set xs) => evalAction.evalOneOfList (workerResult v) (sortVals xs)
    | _ => ([],true)) = _
  rw [atoms_eval]
  exact collect_eq _ _

namespace Sample

def finished := Parametric.initialMap 2 sent
def blocked := recordValue finished []
def complete := recordValue finished [.atom 0,.atom 1]
def start := recordValue (Parametric.initialMap 2 waiting) []
def run (v : Val) := evalActionM Surface.elabCfg (Model.env v) (translatedAction 2).a

theorem represented (xs : List Val) :
    Parametric.Record.rep 2 Val.set (fun f _ => ∀ i, f i = sent) (recordValue finished xs) :=
  ⟨finished,_,xs,rfl,Parametric.initialTable 2 sent,fun _ => rfl⟩

theorem blockedCase :
    observed (instanceAtSize 2 (by decide)) blocked = false ∧ run blocked = ([],false) := by
  exact ⟨by kernel_rfl,by kernel_rfl⟩

theorem stutterCase : run complete = ([complete,complete],false) := by kernel_rfl

theorem mixedCase : run (recordValue finished [.atom 1]) =
    ([recordValue finished [.atom 1]],false) := by kernel_rfl

-- Outside the total-table representation, an absent second row reports a
-- fault without discarding the first worker's result.
def partialRows : Parametric.Entries := [(.atom 0,waiting)]
theorem faultCase : run (recordValue partialRows []) =
    ([publishValue partialRows [] (.atom 0)],true) := by kernel_rfl

#print axioms blockedCase
#print axioms stutterCase
#print axioms faultCase
run_cmd audit ``represented
run_cmd audit ``blockedCase
run_cmd audit ``stutterCase
run_cmd audit ``mixedCase
run_cmd audit ``faultCase
run_cmd audit ``workerOrder
end Sample
end F0029.Induction.Run
