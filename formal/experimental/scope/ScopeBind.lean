import Surface.Json
import ScopeReceipt

/-!
# Binding leaf (#581)

A per-request template, compiled in a fresh work directory by
`just experimental-scope-bind`. It reads `surface.json` (the verifier's own export of the
input), `selection` and `options.json` (the command-line settings as name and value pairs),
computes `Scope.admitted` with the frozen limits, and writes `binding.json`. A refused
input writes `null`. Nothing from the receipt under test is read here.
-/

namespace Scope.Bind
open Lean Surface Scope

def occJson (o : OccId) : Json :=
  Json.mkObj [("list", toJson (match o.list with | .invariants => "invariants" | .assumptions => "assumptions")),
    ("entry", toJson o.entry), ("index", toJson o.index), ("key", toJson o.key),
    ("lo", toJson o.lo), ("hi", toJson o.hi)]

def checkJson (c : CheckId) : Json :=
  Json.mkObj [("field", toJson c.field), ("name", toJson c.name), ("site", toJson c.site),
    ("lo", toJson c.lo), ("hi", toJson c.hi)]

def slotJson : Slot → Json
  | .generated => toJson "generated"
  | .request i => Json.mkObj [("request", toJson i)]

def bindingJson (b : Binding) : Json :=
  Json.mkObj [("mode", toJson (match b.mode with | .proofOnly => "proof_only" | .engineLinked => "engine_linked")),
    ("model", toJson b.model),
    ("options", toJson (b.options.map fun (n, v) => [n, v])),
    ("invariants", Json.arr (b.invariants.map occJson).toArray),
    ("assumptions", Json.arr (b.assumptions.map occJson).toArray),
    ("generated", Json.arr (b.generated.map checkJson).toArray),
    ("deadlock", toJson b.deadlock.enabled),
    ("slots", Json.arr (b.slots.map slotJson).toArray)]

/-- The frozen depth bound, as in the classifier note. -/
def lim : Limits := ⟨127⟩

def run : IO Unit := do
  let surface ← IO.FS.readFile "surface.json"
  let model ← IO.FS.readFile "selection"
  let opts ← IO.ofExcept <| (Json.parse (← IO.FS.readFile "options.json")).bind
    (fromJson? (α := List (String × String)))
  let g ← IO.ofExcept <| (Json.parse surface).bind decodeGraph
  let out := match admitted lim g ⟨model, opts⟩ with
    | some b => bindingJson b
    | none => Json.null
  IO.FS.writeFile "binding.json" out.compress

#eval run

end Scope.Bind
