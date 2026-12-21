import Seed

/- Independent kernel commands on the same freshly quoted original rows.
   No proof consumes a timing, and there is no assembly in this file. -/
namespace F0029.Indexed.Sample
open SpockIR Certificate273
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

private def eachRow (p : Ctx → Val → Bool) (input : Proposal) (i : Nat) : Bool :=
  match Ctx.load input.program, input.table[i]? with
  | .ok c, some xs => xs.all (p c)
  | _, _ => false

private def properties (c : Ctx) (x : Val) : Bool :=
  c.prog.model.invariants.all fun f => holds (c.predicate f x)

private def edges (input : Proposal) (i : Nat) : Bool :=
  match Ctx.load input.program, input.table[i]?, input.hints[i]? with
  | .ok c, some xs, some js => xs.length == js.length &&
    (xs.zip js).all fun pair => targets input.table ((oracle c).succ pair.1) pair.2
  | _, _, _ => false

-- Force the raw action through construction of the single candidate.
-- This cardinality claim is specific to the ring measurement.
private def actionOnly (c : Ctx) (x : Val) : Bool :=
  (c.successors x).toOption.any fun ys => ys.length == 1
