import RustSearchRows

/- Executable inventory only. Exercise the unchanged installed readers on
   the retained values. No proposal, search or receipt construction. -/
namespace Effects.Probe
open F0029.RustSearch

private abbrev Digits := Int × Int × Int × Int

private def inspect (p : SpockIR.Program) (v : SpockIR.Val) : IO Digits := do
  let .struct 1 [l, r, table] := v | throw <| IO.userError "expected State"
  let .map [(.int 0, a), (.int 1, b)] := table | throw <| IO.userError "expected Node keys"
  let cell := fun (x : SpockIR.Val) => do
    let .struct 0 [.int n] := x | throw <| IO.userError "expected Cell"
    unless (scalar p (.int n)).isSome && (scalar p x).isNone do
      throw <| IO.userError "unexpected scalar boundary"
    return n
  unless [l, r, table].all (fun x => (fieldValue p x).isNone) && (sourceState p v).isNone do
    throw <| IO.userError "unexpected source reader boundary"
  return (← cell l, ← cell r, ← cell a, ← cell b)

private def crossing (ds : List Digits) (swap : Digits → Digits) : IO Nat := do
  let crossed := ds.map swap
  unless crossed.all ds.contains do throw <| IO.userError "changed product set"
  return ds.countP fun d => d != swap d

private def probe (stem : String) : IO Unit := do
  let j ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile (stem ++ ".json"))
  let p ← IO.ofExcept <| j.getObjVal? "program" >>= SpockIR.decodeProgram
  let rows ← IO.ofExcept <| CertifiedRun.readRows p j "cover"
  let .ok ctx := SpockIR.Ctx.load p | throw <| IO.userError "IR load failed"
  let .ok starts := ctx.initStates | throw <| IO.userError "IR initialization failed"
  unless rows.length == 625 && decide (starts = rows.take 1) && rows.all (CertifiedRun.good ctx)
      && (coreRows p rows).length == rows.length && (sourceRows p rows).isNone do
    throw <| IO.userError "unexpected reader, start or IR checks"
  let ds ← rows.mapM (inspect p)
  let plain ← crossing ds fun (l, r, x, y) => (r, l, x, y)
  let keyed ← crossing ds fun (l, r, x, y) => (l, r, y, x)
  unless ds.eraseDups.length == rows.length && plain == 500 && keyed == 500 do
    throw <| IO.userError "unexpected coordinate counts"
  IO.println s!"{stem}: {rows.length} typed, IR start matches, 0 source rows accepted"
  IO.println s!"first frontier {repr (ds.take 5)}, swaps change {plain} direct and {keyed} keyed"

#eval probe "two_counters"
#eval probe "init_order"
end Effects.Probe
