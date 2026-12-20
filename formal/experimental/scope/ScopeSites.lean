import Surface.Json
import ScopeReceipt

/-!
# Every refusal of one input (#536)

A per-snapshot template, compiled in a fresh work directory by
`just experimental-scope-sites` (`ci/refusal_ledger`). It reads `manifest.jsonl`, one
`surface_ast_dump` graph per line, and for every model of every graph runs the accepted
classifier with the frozen limits. For each model it writes one line of `sites.jsonl`:

* whether the input is in scope, and the first refusal;
* every failing site in catalog order, not only the first, with its typed refusal;
* every request element site of the selected model, each with its own refusal or none.

`classifyInput` still decides the input. This leaf only reads the catalog it ranks, so a
first refusal can no longer hide a later unsupported request. The order of a refusal list is
the classifier's source order, and the rank ordering that picks `first` is applied by
`classifyInput`, never recomputed here. Nothing from the translator or the checker is read.
-/

namespace Scope.Sites
open Lean Surface Scope

def spanFields (s : Span) : List (String × Json) := [("lo", toJson s.lo), ("hi", toJson s.hi)]

def refusalJson : Refusal → Json
  | .units reason s => Json.mkObj ([("kind", toJson "units"), ("reason", toJson reason)] ++ spanFields s)
  | .frame e k s => Json.mkObj ([("kind", toJson "frame"), ("entry", toJson e), ("key", toJson k)] ++ spanFields s)
  | .order i s exp act => Json.mkObj ([("kind", toJson "order"), ("index", toJson i), ("expected", toJson exp),
      ("actual", toJson act)] ++ spanFields s)
  | .request e i k s => Json.mkObj ([("kind", toJson "request"), ("entry", toJson e), ("index", toJson i),
      ("key", toJson k)] ++ spanFields s)
  | .strengthening e s => Json.mkObj ([("kind", toJson "strengthening"), ("entry", toJson e)] ++ spanFields s)
  | .setting n => Json.mkObj [("kind", toJson "setting"), ("name", toJson n)]
  | .declaration k s => Json.mkObj ([("kind", toJson "declaration"), ("key", toJson k)] ++ spanFields s)
  | .recursion k s => Json.mkObj ([("kind", toJson "recursion"), ("key", toJson k)] ++ spanFields s)
  | .forwardCall a b s => Json.mkObj ([("kind", toJson "forwardCall"), ("caller", toJson a),
      ("callee", toJson b)] ++ spanFields s)
  | .expression r s => Json.mkObj ([("kind", toJson "expression"), ("rule", toJson r)] ++ spanFields s)
  | .constValue k r s => Json.mkObj ([("kind", toJson "constValue"), ("key", toJson k),
      ("rule", toJson r)] ++ spanFields s)
  | .literal s => Json.mkObj ([("kind", toJson "literal")] ++ spanFields s)
  | .bounds k s => Json.mkObj ([("kind", toJson "bounds"), ("key", toJson k)] ++ spanFields s)
  | .depth s => Json.mkObj ([("kind", toJson "depth")] ++ spanFields s)
  | .generic k s => Json.mkObj ([("kind", toJson "generic"), ("key", toJson k)] ++ spanFields s)

def listName : RequestList → String
  | .invariants => "invariants"
  | .assumptions => "assumptions"

def elementJson (o : RequestOcc) (d : Decls) : Json :=
  Json.mkObj [("list", toJson (listName o.list)), ("entry", toJson o.entry), ("index", toJson o.index),
    ("key", toJson o.key), ("lo", toJson o.span.lo), ("hi", toJson o.span.hi),
    ("refusal", match elementTest o d with
      | some r => refusalJson r
      | none => Json.null)]

def elementSite : Site → Option Json
  | .element o d => some (elementJson o d)
  | _ => none

/-- The frozen depth bound, as in the classifier note. -/
def lim : Limits := ⟨127⟩

def options (model : String) : List (String × String) :=
  [("experimental-certify", "finite"), ("json", ""), ("model", model)]

def record (g : Graph) (model : String) : Json :=
  let call : Invocation := ⟨model, options model⟩
  let ordered := Scope.ordered (sites lim g call)
  let failing := ordered.filterMap fun s => siteTest s
  let outcome := classifyInput lim g call
  let (inScope, first) := match outcome with
    | .inScope _ => (true, Json.null)
    | .refused r => (false, refusalJson r)
  Json.mkObj [("entry", toJson g.entry), ("model", toJson model), ("in_scope", toJson inScope),
    ("first", first), ("refusals", Json.arr (failing.map refusalJson).toArray),
    ("elements", Json.arr (ordered.filterMap elementSite).toArray)]

def run : IO Unit := do
  let mut out : Array String := #[]
  for line in (← IO.FS.lines "manifest.jsonl") do
    let g ← IO.ofExcept <| (Json.parse line).bind decodeGraph
    for m in g.models do
      out := out.push (record g m).compress
  IO.FS.writeFile "sites.jsonl" ("\n".intercalate out.toList ++ "\n")

#eval run

end Scope.Sites
