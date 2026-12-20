import RustSearchVerify

/- Capture controls only. This module may depend on the verifier.
   Neither the verifier nor any parent imports it. -/
namespace F0029.RustSearch.Run
set_option Elab.async false
set_option maxRecDepth 32768

theorem result :
    (capture.1.id.model = "one_proc" ∧ Established capture.1 (.closure 3)) ∨
    (capture.1.id.model = "two_procs" ∧
      Established capture.1 (.invariant "State::no_lost_update" 0 0 5)) := by
  have cases : (capture.1.id.model = "one_proc" ∧ capture.2 = .closure 3) ∨
      (capture.1.id.model = "two_procs" ∧
        capture.2 = .invariant "State::no_lost_update" 0 0 5) := by decide +kernel
  have h := verified
  rcases cases with ⟨id,out⟩ | ⟨id,out⟩
  · exact .inl ⟨id,out ▸ h⟩
  · exact .inr ⟨id,out ▸ h⟩

#print axioms result
run_cmd Induction.audit ``result

run_cmd do
  let env ← Lean.getEnv
  let mut rows : Array (String × Array String) := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    rows := rows.push (name.toString, data.imports.map fun i => i.module.toString)
  IO.FS.writeFile "proof-imports.json" (Lean.toJson rows).compress

end F0029.RustSearch.Run
