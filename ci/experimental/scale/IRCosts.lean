import Seed

namespace F0029.Indexed.Sample
open SpockIR Certificate273
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
private def tick (file label : String) : IO Unit :=
  IO.FS.withFile file .append fun f => do f.putStrLn s!"{label} {← IO.monoNanosNow}"

private noncomputable def slice (offset : Nat) (f : Ctx → List Val → List (List Addr) → Bool) : Bool :=
  match Ctx.load d.program, d.table[offset / 16]?, d.hints[offset / 16]? with
  | .ok c, some xs, some hs => decide (xs.length = 16) && f c xs hs
  | _, _, _ => false

noncomputable def costBase (i : Nat) := slice i fun _ xs _ => decide (xs.length = 16)
noncomputable def costGood (i : Nat) := slice i fun c xs _ => xs.all (CertifiedRun.good c)
noncomputable def costStep (i : Nat) := slice i fun c xs _ => xs.all fun x => (c.successors x).toOption.isSome
noncomputable def costLocal (i : Nat) := localOnly d (i / 16)
noncomputable def costTargets (i : Nat) := slice i fun c xs hs =>
  (xs.zip hs).all fun (x, js) => targets d.table ((oracle c).succ x) js
noncomputable def costFull (i : Nat) := piece d (i / 16)
