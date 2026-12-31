import Lean

/- Test-only copies. Change one declaration in the module data and rebuild
the lookup tries as well. No executable code from these copies is used. -/
open Lean

def main (args : List String) : IO Unit := do
  let [src, dst, mode] := args | throw <| IO.userError "expected source, destination and mutation"
  let (data, _) ← readModuleData src
  let mut changes := 0
  let mut constants := #[]
  for c in data.constants do
    let changed := match c with
      | .thmInfo t =>
        if mode == "stray" && t.name == `F0.V11.Compiled.Routing.route_reserved then
          ConstantInfo.thmInfo { t with value := mkConst ``True.intro }
        else c
      | .defnInfo d =>
        if d.name == `F0.V11.Compiled.Routing.route then
          match mode with
          | "unsafe" => .defnInfo { d with safety := .unsafe }
          | "partial" => .defnInfo { d with safety := .partial }
          | _ => c
        else c
      | _ => c
    if changed != c then
      changes := changes + 1
      IO.println s!"MUTATION {mode} {c.name}"
    constants := constants.push changed
  unless changes == 1 do throw <| IO.userError "expected exactly one changed declaration"
  saveModuleDataParts `Route #[(dst, { data with constants })]
