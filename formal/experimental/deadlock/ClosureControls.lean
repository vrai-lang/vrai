import RustSearchQuote

/- Test-only controls on parent-retained captures. Never emit a claim. -/
namespace F0029.RustSearch.ClosureControls
open Lean (Json toJson)

def refuse {α} (label : String) (x : Except String α) : Except String Unit := do
  if let .ok _ := x then throw s!"accepted {label}"

def check (raw : Json) (model : String) (enabled : Bool) : Except String Unit := do
  let p ← decode raw
  let result ← inspect p
  let a ← prepare p
  unless p.id.model == model && p.program.model.deadlock == enabled &&
      a.binding.deadlock.enabled == enabled && a.translation.model.M.deadlock == enabled &&
      a.core.source.frame.header.deadlock == enabled do throw "unexpected original policy"
  for checks in [requiredChecks (!enabled), ["initialization"], ["initialization","deadlock"],
                 ["type_checks","initialization"], p.observed.mandatory ++ ["deadlock"]] do
    refuse "wire mandatory" (decode (raw.setObjVal! "mandatory" (toJson checks)))
    let changed := {p with observed := {p.observed with mandatory := checks}}
    if decide (Observed changed) then throw "typed inventory was not enforced"
    refuse "typed mandatory" (inspect changed)
  refuse "dropped requests" (decode (raw.setObjVal! "requests" (.arr #[])))
  refuse "dropped typed requests" (inspect {p with requests := []})
  let b := {a.binding with deadlock := .explicit 0 (!enabled) 0 0}
  refuse "Scope policy" (align p a.recorded a.translation b a.core)
  if SourceSem.Outcome.agrees p.graph p.id.model b then throw "independent policy mismatch"
  let t := a.translation
  let h := t.model.ok
  let other : Pipeline.Surface.Tr.TModel := ⟨{t.model.M with deadlock := !enabled}, t.model.S,
    ⟨h.init,h.next,h.invs,h.fairness,h.constraints,h.stepConstraints,h.stepProps,h.terminal,h.assumes⟩⟩
  let changed := {t with model := other}
  refuse "production policy" (align p a.recorded changed a.binding a.core)
  let m := {p.program.model with deadlock := !enabled}
  let ir := {p.program with model := m}
  let obs := {p.observed with mandatory := requiredChecks (!enabled)}
  refuse "IR policy and matching inventory" (inspect {p with program := ir, observed := obs})
  if model == "halt" then
    let .deadlock 3 := result | throw "expected three-state deadlock"
    let .deadlock xs := p.answer | throw "expected retained trace"
    for i in [:xs.length] do
      let rest := xs.eraseIdx i
      refuse "missing deadlock state" (inspect {p with answer := .deadlock rest})
      if Blocked.dead a.ir rest then throw "IR accepted shortened trace"
    refuse "reversed trace" (inspect {p with answer := .deadlock xs.reverse})
    refuse "renamed deadlock" (decode (raw.setObjVal! "name" (.str "State::bounded")))
    refuse "downgraded trace" (decode (raw.setObjVal! "schema" (.str "vrai.rust-search/1")))
    refuse "deadlock as invariant" (inspect {p with answer := .invariant "State::bounded" xs})
    refuse "foreign origin" (inspect {p with observed := {p.observed with origin := none}})
    refuse "changed exit" (inspect {p with observed := {p.observed with exit := 12}})
    let closure := {p with
        answer := .closure xs
        observed := {p.observed with origin := none, exit := 0}}
    refuse "blocked trace as closure" (inspect closure)
  else if enabled then
    let .closure 4 := result | throw "expected four-state handshake"
    let .closure xs := p.answer | throw "expected Rust closure"
    let blocked := {p with
        answer := .deadlock xs
        observed := {p.observed with origin := some p.id, exit := 11}}
    refuse "live handshake as deadlock" (inspect blocked)
    for i in [:xs.length] do
      let rest := xs.eraseIdx i
      refuse "adjusted count" (inspect {p with answer := .closure rest, distinct := rest.length})
      refuse "IR omission" (CertifiedRun.cover a.ir rest)
      let some ss := sourceRows p.program rest | throw "corrupt row encoding"
      let tree := Pipeline.Tree.ofList (ordered (coreRows p.program rest))
      if Finite.accepts a.core (.closure tree) || SourceSem.checkSafe p.graph model ss then
        throw "F0029 or independent source accepted incomplete cover"
    refuse "deadlock as closure" (decode (raw.setObjVal! "exit" (toJson (11 : Nat))))
    refuse "untyped violation" (decode ((raw.setObjVal! "exit" (toJson (11 : Nat))).setObjVal!
      "kind" (.str "deadlock")))
    let replay := {p with
        answer := .invariant "State::inv" xs
        observed := {p.observed with origin := some p.id, exit := 12}}
    if decide (Observed replay) then
      throw "enabled policy admitted a replay"

run_cmd do
  for (model, enabled) in [("one_proc",false), ("two_procs",false), ("three_rms",false), ("mc",true), ("halt",true)] do
    let data ← IO.FS.readFile (System.FilePath.mk model / "rust-run.json")
    IO.ofExcept (Lean.Json.parse data >>= fun raw => check raw model enabled)
    Lean.logInfo m!"{model}: original accepted, policy and inventory substitutions rejected"

#print axioms Links.deadlockPolicy
end F0029.RustSearch.ClosureControls
