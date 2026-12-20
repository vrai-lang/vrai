import FamilyModelEvidence

/-! Post-disclosure anchor controls. Each rejection uses an observable
clause of the frozen contract, without comparing target syntax. -/
namespace F0029.Induction.Run.Corruptions
open Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

private def member := instanceAtSize header.labels.length evidenceAnchor.2.2
private def emitted := emittedModel header.labels.length
private theorem faithful : ModelAgreement member emitted :=
  (evidenceModel _ evidenceAnchor.2.2).2.2.2.2

private def swapFirst : List α → List α
  | a :: b :: more => b :: a :: more
  | xs => xs

-- Choice emission nests a multi-arm initializer to the right.
private def arms : Action → List Action
  | .any [a,b] => a :: arms b
  | a => [a]

private def branches := arms emitted.init
private def starts := startOutcomes emitted.init
private def cut := Action.any branches.dropLast

private theorem rejectInit (a : Action) (bad : startOutcomes a ≠ starts) :
    ¬ ModelAgreement member { emitted with init := a } :=
  fun h => bad (h.initial.outcomes.trans faithful.initial.outcomes.symm)

-- On a repeated result the set of states is unchanged. On a failing
-- last arm even the entire successful list stays identical.
theorem rejectLastArm :
    startOutcomes (.any branches) = starts ∧
    (if starts.2 then
       startOutcomes cut = (starts.1,false)
     else
       startOutcomes cut = (starts.1.dropLast,false) ∧
       (startOutcomes cut).1 = (if starts.1 = starts.1.eraseDups then
         starts.1.take 1 else starts.1.eraseDups)) ∧
    ¬ ModelAgreement member { emitted with init := cut } :=
  ⟨by kernel_rfl,by decide +kernel,rejectInit cut (by decide +kernel)⟩

-- Exchange two results, or duplicate the successful arm when the other
-- arm faults. A pure permutation cannot distinguish a singleton list.
private def changed := Action.any
  (if starts.2 then branches.take 1 ++ branches else swapFirst branches)

theorem rejectOrderOrMultiplicity :
    startOutcomes changed =
      (if starts.2 then starts.1 ++ starts.1 else swapFirst starts.1, starts.2) ∧
    ¬ ModelAgreement member { emitted with init := changed } ∧
    ¬ ModelAgreement member { emitted with init := .any [] } :=
  ⟨by kernel_rfl,rejectInit _ (by decide +kernel),rejectInit _ (by decide +kernel)⟩

-- Change the two scalar fields of a returned record, retaining its map.
private def probe (b : Bool) (z : Int) : Val :=
  match starts.1 with
  | .pair _ (.pair _ table) :: _ => .pair (.bool b) (.pair (.int z) table)
  | _ => .bool false

private def readings (v : Val) (xs : List Expr) :=
  xs.map (evalM machineCfg .empty (Model.env v))

private theorem rejectInv (xs : List Expr) (v : Val)
    (bad : readings v xs ≠ readings v emitted.invs) :
    ¬ ModelAgreement member { emitted with invs := xs } :=
  fun h => bad ((h.predicates.observations v).trans (faithful.predicates.observations v).symm)

private def checks := emitted.invs
private def outside := probe true (-1)

-- Witness the generated slot independently of the number of predicates.
theorem rejectBounds :
    predicateAt (Model.env outside) checks 0 = some (.ok (.bool false)) ∧
    predicateAt (Model.env outside) checks 1 = some (.ok (.bool true)) ∧
    ¬ ModelAgreement member { emitted with invs := checks.tail } ∧
    ¬ ModelAgreement member { emitted with invs := checks.take 1 ++ checks } ∧
    ¬ ModelAgreement member { emitted with invs := swapFirst checks } :=
  ⟨by kernel_rfl,by kernel_rfl,rejectInv _ outside (by decide +kernel),
    rejectInv _ outside (by decide +kernel),rejectInv _ outside (by decide +kernel)⟩

private def reordered := checks.take 1 ++ swapFirst checks.tail
private def redirected := checks.take 1 ++ (checks.drop 2).take 1 ++ checks.drop 2

theorem rejectOccurrences :
    reordered.length = checks.length ∧ redirected.length = checks.length ∧
    ¬ ModelAgreement member { emitted with invs := checks.dropLast } ∧
    ¬ ModelAgreement member { emitted with invs := checks ++ checks.tail.take 1 } ∧
    ¬ ModelAgreement member { emitted with invs := reordered } ∧
    ¬ ModelAgreement member { emitted with invs := redirected } :=
  ⟨by kernel_rfl,by kernel_rfl,rejectInv _ outside (by decide +kernel),
    rejectInv _ outside (by decide +kernel),rejectInv _ (probe false 0) (by decide +kernel),
    rejectInv _ (probe false 0) (by decide +kernel)⟩

-- On a malformed input the declared check faults. Replacing it by
-- false keeps the list length and loses that fault.
private def masked := checks.take 1 ++ .boolLit false :: checks.drop 2

theorem rejectPredicateFault :
    predicateAt (Model.env (.bool false)) checks 1 = some .err ∧
    predicateAt (Model.env (.bool false)) masked 1 = some (.ok (.bool false)) ∧
    ¬ ModelAgreement member { emitted with invs := masked } :=
  ⟨by kernel_rfl,by kernel_rfl,rejectInv _ (.bool false) (by decide +kernel)⟩

private def premises (xs : List Expr) :=
  xs.map (evalM machineCfg .empty (fun _ => none))

private theorem rejectClosed (xs : List Expr)
    (bad : premises xs ≠ premises emitted.assumes) :
    ¬ ModelAgreement member { emitted with assumes := xs } :=
  fun h => bad (h.predicates.premises.trans faithful.predicates.premises.symm)

-- False becomes true. True and a checked arithmetic fault become false.
private def replacement : List Expr :=
  [.boolLit (premises emitted.assumes == [.ok (.bool false)])]

theorem rejectAssumptions :
    emitted.assumes.length = replacement.length ∧
    (premises emitted.assumes, premises replacement) ∈
      [([.ok (.bool true)],[.ok (.bool false)]), ([.ok (.bool false)],[.ok (.bool true)]),
       ([.err],[.ok (.bool false)])] ∧
    ¬ ModelAgreement member { emitted with assumes := [] } ∧
    ¬ ModelAgreement member { emitted with assumes := emitted.assumes ++ emitted.assumes } ∧
    ¬ ModelAgreement member { emitted with assumes := replacement } :=
  ⟨by kernel_rfl,by decide +kernel,rejectClosed _ (by decide +kernel),
    rejectClosed _ (by decide +kernel),rejectClosed _ (by decide +kernel)⟩

private def first := starts.1.headD (.bool false)
private def twice := Action.any [emitted.next,emitted.next]

private theorem rejectStep (a : Action)
    (bad : emitted.evA (Model.env first) a ≠ emitted.evA (Model.env first) emitted.next) :
    ¬ ModelAgreement member { emitted with next := a } :=
  fun h => bad ((h.successors first).trans (faithful.successors first).symm)

theorem rejectSuccessors :
    first ∈ starts.1 ∧
    emitted.evA (Model.env first) emitted.next = ([first],false) ∧
    emitted.evA (Model.env first) twice = ([first,first],false) ∧
    ¬ ModelAgreement member { emitted with next := twice } ∧
    ¬ ModelAgreement member { emitted with next := .any [] } :=
  ⟨by decide +kernel,by kernel_rfl,by kernel_rfl,
    rejectStep _ (by decide +kernel),rejectStep _ (by decide +kernel)⟩

theorem rejectPolicy :
    ¬ ModelAgreement member { emitted with deadlock := !emitted.deadlock } := by
  intro h
  have bad : (!emitted.deadlock) = emitted.deadlock :=
    h.predicates.policy.trans faithful.predicates.policy.symm
  simp at bad

#print axioms rejectLastArm
#print axioms rejectOrderOrMultiplicity
#print axioms rejectBounds
#print axioms rejectOccurrences
#print axioms rejectPredicateFault
#print axioms rejectAssumptions
#print axioms rejectSuccessors
#print axioms rejectPolicy
run_cmd audit ``rejectLastArm
run_cmd audit ``rejectOrderOrMultiplicity
run_cmd audit ``rejectBounds
run_cmd audit ``rejectOccurrences
run_cmd audit ``rejectPredicateFault
run_cmd audit ``rejectAssumptions
run_cmd audit ``rejectSuccessors
run_cmd audit ``rejectPolicy
end F0029.Induction.Run.Corruptions
