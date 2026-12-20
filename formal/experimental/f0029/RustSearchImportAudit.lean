import RustSearchQuote
import RustSearchProbes

/- Separate from both the verifier and the controls. Record what Lean
   actually loaded, including transitive imports of cached parents. -/
run_cmd do
  let env ← Lean.getEnv
  let mut rows : Array (String × Array String) := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    rows := rows.push (name.toString, data.imports.map fun i => i.module.toString)
  IO.FS.writeFile "rust-imports.json" (Lean.toJson rows).compress
