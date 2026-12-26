import Verify
open F0.V11 F0.V11.Sym
namespace Job

-- The proposal has no model starts. The source states one. Instantiating
-- the reading with the actual table must restore it and both requests.
example : fair.base.steps.context.base.starts = [] := kernel_rfl%
example : ((WithinRank.read subject model).map fun c =>
    (c.base.steps.context.base.starts.length, c.judged.length)) = some (1, 2) := kernel_rfl%

-- Attempt to reuse the first map's opening proof on a program with a
-- second, illegal start. Its first start still has the original image.
def extra : FairContext := (WithinRank.read subject "extra_start").get (of_decide_eq_true kernel_rfl%)
def eitherStart : Nat := initPlace% "graph.json" "extra_start"
def extraMap : Refined := (extra.all[0]?).get (of_decide_eq_true kernel_rfl%)

example : extra.base.steps.context.base.starts.map extraMap.opened = [true, false] := kernel_rfl%
example : openedRun extra.base.steps.context hint eitherStart extraMap map0 0
    map0.openedSubs.length 0 (longest map0.openedSubs) = false := kernel_rfl%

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
