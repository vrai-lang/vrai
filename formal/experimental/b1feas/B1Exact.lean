import B1Ordinary
import B1Equiv
import RustSearchQuotation

namespace B1Feas

elab "probeIR% " id:str : term => do
  let raw ← IO.FS.readFile (id.getString ++ "/ir.json")
  match Lean.Json.parse raw >>= SpockIR.decodeProgram with
  | .ok prog => return Lean.toExpr prog
  | .error msg => throwError "{msg}"

def program : SpockIR.Program := probeIR% "die_hard"

def exactCheck (g : Surface.Graph) (p : SpockIR.Program) : Bool :=
  match SpockIR.Ctx.load p, F0029.Machine.produce g p.model.name with
  | .ok ir, some core => F0029.Finite.ready core && compareIR ir core.model 32
  | _, _ => false

def Operational (g : Surface.Graph) (p : SpockIR.Program) : Prop :=
  accepted g p.model.name = true ∧ CertifiedRun.continuationFree p = true ∧
  ∃ ir core c l, SpockIR.Ctx.load p = .ok ir ∧
    F0029.Machine.produce g p.model.name = some core ∧ F0029.Finite.ready core = true ∧
    Pipeline.Lowering.mkCx ir = some c ∧
    Pipeline.Lowering.liftModel c Pipeline.Lowering.liftFuel = some l ∧
    ModelEquiv l core.model ∧ (Pipeline.SafeC l ↔ Pipeline.SafeC core.model)

theorem operational {g} {p : SpockIR.Program} (plain : accepted g p.model.name = true)
    (order : CertifiedRun.continuationFree p = true) (ok : exactCheck g p = true) :
    Operational g p := by
  unfold exactCheck at ok
  split at ok
  · next ir core loaded made =>
    obtain ⟨ready,eq⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨_,⟨c,l,cx,lift,ev,safe⟩,_⟩ := comparison eq
    exact ⟨plain,order,ir,core,c,l,loaded,made,ready,cx,lift,ev,safe⟩
  · contradiction

set_option maxHeartbeats 9000000
set_option maxRecDepth 32768
set_option pp.maxSteps 140
-- Hold the loaded IR, ready core and order gate fixed across both checks.
private def depthPair (g : Surface.Graph) (p : SpockIR.Program) : Option (Bool × Bool) := do
  let ir ← (SpockIR.Ctx.load p).toOption
  let core ← F0029.Machine.produce g p.model.name
  guard (F0029.Finite.ready core)
  return (compareIR ir core.model 32, compareIR ir core.model 40)

theorem depth_boundary :
    depthPair (probeGraph% "arms40") (probeIR% "arms40") = some (false,true) := by decide +kernel

theorem singleton_compared :
    exactCheck (probeGraph% "arms1") (probeIR% "arms1") = true := by decide +kernel
theorem guard_compared :
    exactCheck (probeGraph% "call_guard") (probeIR% "call_guard") = true := by decide +kernel
theorem predicate_compared :
    exactCheck (probeGraph% "call_pred") (probeIR% "call_pred") = true := by decide +kernel
theorem die_compared : exactCheck die program = true := by decide +kernel
theorem die_operational : Operational die program :=
  operational die_checked (by decide +kernel) die_compared
#print axioms die_operational

end B1Feas
