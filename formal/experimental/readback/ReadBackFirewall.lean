import ReadBackReading
import Lean

/- Inspect the actual transitive environment in isolation, before importing
   any packet quotation, demonstration or corruption-control modules. -/
run_cmd do
  let roots := #["Init","Lean","Std"]
  let actual := (← Lean.getEnv).header.moduleNames.toList.map (·.toString)
    |>.filter (fun n => !roots.contains ((n.splitOn ".").headD ""))
  let allowed := (← IO.FS.readFile "receipt.modules").splitOn "\n" |>.filter (· != "")
  unless actual.mergeSort == allowed do
    throwError "unexpected receipt environment: {actual.filter (!allowed.contains ·)}; missing: {allowed.filter (!actual.contains ·)}"
  IO.println s!"PASS keyed statement dependency firewall {actual.length}"
