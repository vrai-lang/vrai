import ScaleInput

/- Breakdown of stock kernel work. Each example is an independent check,
   never an endpoint or a substitute for the whole-cover theorem. -/
namespace F0029.RustSearch.Scale
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

private def mark (stage : String) : IO Unit := do
  IO.FS.withFile "kernel-phases" .append fun h => do
    h.putStrLn s!"{stage} {← IO.monoNanosNow}"

def project (work : SpockIR.Ctx → List SpockIR.Val → Bool)
    (input : SpockIR.Program × List SpockIR.Val) : Bool :=
  match SpockIR.Ctx.load input.1 with
  | .error _ => false
  | .ok c => work c input.2

run_cmd do mark "begin"
def data : SpockIR.Program × List SpockIR.Val := scaleIR%
run_cmd do mark "quote"
example : project (fun c _ => CertifiedRun.initial c) data = true := by decide +kernel
run_cmd do mark "initial"
example : project (fun c xs => xs.all (CertifiedRun.row c)) data = true := by decide +kernel
run_cmd do mark "rows"
example : project Certificate273.closure data = true := by decide +kernel
run_cmd do mark "closure"
example : data.2.Nodup := by decide +kernel
run_cmd do mark "nodup"
end F0029.RustSearch.Scale
