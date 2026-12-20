import ReadBackLiveQuote

/- Select once, on the original graph. Premise checks here only give early
   diagnostics. The kernel must still check every link on the same wire. -/
namespace F0029.RustSearch.ReadBack.Live
open Pipeline Pipeline.Surface
set_option Elab.async false

def selectRoute (j : Lean.Json) : Except String String := do
  let p ← decode j
  match route p.graph p.id.model with
  | none => throw "no unique route"
  | some .plain => return "plain"
  | some (.keyed iface handler) =>
    unless iface == "Log" && ((handler == "Tail" && p.id.model == "tail") ||
        (handler == "Zero" && p.id.model == "zero")) do throw "unsupported handler selection"
    let some a := admit p | throw "keyed admission refused"
    let (_, extra) ← withSites j
    unless (Keyed.catalog p extra a.layout).isSome do throw "declaration site mismatch"
    let [q] := p.requests | throw "expected one request"
    unless q.name == "State::read_back" && q.position == 0 && q.occurrence == 0 &&
        p.program.model.invariants.length == 1 &&
        (Keyed.binding p a.layout).isSome do throw "request slot mismatch"
    let some e := Keyed.produce p.graph p.id.model | throw "keyed evidence refused"
    let .ok st := Front.run p.graph p.id.model | throw "recording refused"
    let .ok t := Tr.accept p.graph p.id.model | throw "translation refused"
    let pub ← Keyed.published st t
    unless Keyed.agreesWith p e pub do throw "published request mismatch"
    unless Lowering.checkLowering a.ir t.model.M do throw "lowering mismatch"
    let ss := a.initial :: a.more
    match p.answer with
    | .closure _ =>
      unless handler == "Tail" && SourceSem.checkSafe p.graph p.id.model ss do
        throw "closure refused"
    | .invariant name _ =>
      unless handler == "Zero" && name == q.name &&
          SourceSem.checkReported p.graph p.id.model ss (.predicateFalse 0) do
        throw "named replay refused"
    return p.id.model

run_cmd do
  IO.FS.writeFile "route-imports.json" (importGraph (← Lean.getEnv)).compress
  let raw ← IO.FS.readFile "rust-run.json"
  let j ← IO.ofExcept (Lean.Json.parse raw)
  let choice ← IO.ofExcept (selectRoute j)
  if choice != "plain" then
    let p ← IO.ofExcept (decode j)
    IO.FS.writeFile "expected.json" (response p (propose p)).compress
  IO.FS.writeFile "route" choice

end F0029.RustSearch.ReadBack.Live
