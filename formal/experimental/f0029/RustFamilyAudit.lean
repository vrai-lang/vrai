import RustFamilyEstablished

/- Downstream checks only. Do not import this from the packet verifier. -/
namespace F0029.RustSearch.Kernel
set_option Elab.async false
set_option maxRecDepth 32768

theorem threeManagers : capture.1.id.model = "three_rms" ∧
    Established capture.1 (.closure 34) := by
  have n : capture.2.2 = .closure 34 := by kernel_rfl
  exact ⟨by kernel_rfl, n ▸ established⟩

-- A direct cycle fails even if every other proposed edge is correct.
theorem rejectCycleFirst (caller : String) (es : List Plain.Edge) (k : Nat) :
    Plain.traversal ((caller,caller) :: es) (k+1) = false := by
  simp [Plain.traversal,Plain.suffix,Family.Decl.Safe]

#print axioms threeManagers
#print axioms rejectCycleFirst
run_cmd Induction.audit ``threeManagers
run_cmd Induction.audit ``rejectCycleFirst

run_cmd do
  let env ← Lean.getEnv
  let mut rows : Array (String × Array String) := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    rows := rows.push (name.toString, data.imports.map fun i => i.module.toString)
  IO.FS.writeFile "proof-imports.json" (Lean.toJson rows).compress
end F0029.RustSearch.Kernel
