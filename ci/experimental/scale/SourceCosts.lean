import SourceSeed

/- Diagnostic slices. Each declaration is reduced independently by the kernel.
   No issuing proof imports this module. -/
namespace F0029.Indexed.Sample
open SourceSem
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
private def tick (file label : String) : IO Unit :=
  IO.FS.withFile file .append fun f => do f.putStrLn s!"{label} {← IO.monoNanosNow}"

private noncomputable def slice (offset : Nat) (f : Ctx → List Val → List (List SourceIndex.Addr) → Bool) : Bool :=
  match load packet.graph packet.id.model, proposed.table[offset / 32]?, proposed.hints[offset / 32]? with
  | .ready c _, some xs, some hs =>
    decide (16 ≤ xs.length) && f c (xs.take 16) (hs.take 16)
  | _, _, _ => false

noncomputable def costBase (i : Nat) := slice i fun _ xs _ => decide (xs.length = 16)
noncomputable def costFields (i : Nat) := slice i fun _ xs _ => xs.all fun x =>
  match x with
  | .record _ ns vs => ns.all fun n => (SourceSem.field n ns vs.toList).isSome
  | _ => false
noncomputable def costStep (i : Nat) := slice i fun c xs _ => xs.all fun x =>
  match step c x with
  | .done _ false => true
  | _ => false
noncomputable def costPredicates (i : Nat) := slice i fun c xs _ => xs.all fun x =>
  (preds c x).all fun p => decide (p = .verdict .holds)
noncomputable def costDiagnose (i : Nat) := slice i fun c xs _ =>
  xs.all fun x => decide (diagnose c x = .ok none)
noncomputable def costTargets (i : Nat) := slice i fun c xs hs =>
  (xs.zip hs).all fun (x, js) => SourceIndex.targets proposed.table (successors c x) js
noncomputable def costFull (i : Nat) := slice i fun c xs hs => SourceIndex.checked c proposed.table xs hs
