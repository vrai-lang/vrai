import LoadingStart
import SemQuote

namespace F0.Loading.Controls
open Surface SourceSem
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

elab "fixture% " name:str : term => do
  quoteGraph (← IO.FS.readFile (name.getString ++ ".json"))

def exact (g : Graph) : Bool := Id.run do
  let .ok (plan,.ready _ [.record _ ["part"] (.cons (.record _ ["x","flag"]
    (.cons (.int 2) (.cons (.bool true) .nil))) .nil)]) := read g "check" | return false
  let [r] := plan.pending | return false
  let some (.refines [_] _,i) := plan.view.metadata.checked.getLast? | return false
  return i == r.position && r.mapping.name.text == "project" &&
    r.target.name.text == "cases/abstract_model.spock#main"

theorem linked : exact (fixture% "valid") = true := by decide +kernel

def rejection (g : Graph) : String :=
  match read g "check" with
  | .error e => e
  | .ok (_, .gap (.frame s)) | .ok (_, .gap (.construct s _)) => s
  | .ok (_, .gap .fuel) => "fuel"
  | _ => "unexpected"

theorem ranges :
    rejection (fixture% "outside") = "field range" ∧
    rejection (fixture% "empty") = "empty range" ∧
    rejection (fixture% "overflow") = "bound arithmetic" ∧
    rejection (fixture% "underflow") = "bound arithmetic" ∧
    rejection (fixture% "oversized") = "binder budget" ∧
    rejection (fixture% "divisionProduct") = "binder budget" ∧
    rejection (fixture% "oversizedPrefix") = "binder budget" ∧
    rejection (fixture% "badBound") = "bound expression" := by decide +kernel

theorem records :
    rejection (fixture% "badPayload") = "missing field" ∧
    rejection (fixture% "badAlias") = "fuel" ∧
    rejection (fixture% "missing") = "missing field" ∧
    rejection (fixture% "wrong") = "field type" ∧
    rejection (fixture% "unknown") = "unknown field" ∧
    rejection (fixture% "duplicate") = "field given twice" ∧
    rejection (fixture% "unknownRecord") = "modules: unresolved name Absent" ∧
    rejection (fixture% "wrongOwner") = "record identity" := by decide +kernel

theorem entries :
    rejection (fixture% "badTarget") = "modules: unresolved name missing" ∧
    rejection (fixture% "badMethod") = "modules: unresolved member missing" ∧
    rejection (fixture% "badReturn") = "map signature" ∧
    rejection (fixture% "restricted") = "restricted: constraints" ∧
    rejection (fixture% "badEntry") = "unknown: typo" := by decide +kernel

end F0.Loading.Controls

namespace F0.Loading.Controls
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def counts (g : Surface.Graph) (m : String) : Nat × Nat :=
  match read g m with
  | .ok (p,.ready _ xs) => (p.pending.length,xs.length)
  | _ => (0,0)

theorem barriers : counts (fixture% "barriers") "six" = (1,1) := by decide +kernel
theorem channel : counts (fixture% "channel") "three_data" = (0,6) := by decide +kernel

end F0.Loading.Controls
