import DriverProbe

/- Exercise the actual probe on exported development inputs, independently
of the subsequent proposal and verifier. No proof search or certification. -/
open Lean

#eval show IO Unit from do
  let inputs ← IO.ofExcept (Json.parse (← IO.FS.readFile "cases.json"))
  let mut rows := #[]
  for (key, raw) in (← IO.ofExcept inputs.getObj?).toList do
    let g ← IO.ofExcept (Surface.decodeGraph raw)
    let result := match F0029.Driver.supported g "sample" "Actor" with
      | .ok r => r
      | .error e => Json.mkObj [("outcome",.str "unsupported"),("reason",.str e)]
    rows := rows.push (key,result)
  IO.FS.writeFile "readings.json" (Json.mkObj rows.toList).compress
