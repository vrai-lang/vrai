import Verify
open F0.V11 F0.V11.Sym
namespace Job

-- A missing proof tree, even just the last one, must fail.
example : Sym.RankedMap.links context hint ranked fair.judged links.dropLast = false := kernel_rfl%

-- An answer for weak fairness is not an answer for strong fairness.
def strengthen (f : FairRefined) : FairRefined :=
  { f with goals := { f.goals with instances := f.goals.instances.map fun i => { i with strong := true } } }

example : Sym.RankedMap.links context hint ranked (fair.judged.map strengthen) links = false := kernel_rfl%

-- A missing action is a gap, even where the helper would make progress.
def missing (f : FairRefined) : FairRefined :=
  { f with goals := { f.goals with «table» := ⟨[], [], []⟩ } }

example : Sym.RankedMap.links context hint ranked (fair.judged.map missing) links = false := kernel_rfl%

-- Read the mutant independently. All starts and steps of its concrete
-- behavior map correctly, but reusing the positive trees must fail.
def frozen : FairContext := (WithinRank.read subject "stuck").get (of_decide_eq_true kernel_rfl%)

example : frozen.judged.length = 2 := kernel_rfl%
example : frozen.whole.steps.context.base.starts.all (fun v =>
    (match frozen.whole.opens v with | .ok none => true | _ => false) &&
    (frozen.whole.steps.context.base.edges v).all (fun w =>
      match frozen.whole.moves ⟨v, w⟩ with | .ok none => true | _ => false)) = true := kernel_rfl%
example : Sym.RankedMap.links context hint ranked frozen.judged links = false := kernel_rfl%

end Job
