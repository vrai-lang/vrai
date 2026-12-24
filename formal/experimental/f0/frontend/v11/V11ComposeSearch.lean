import V11RefineSearch
import V11ComposeCert

/-!
# Untrusted search for composed models

Explores the normal form and proposes a state set or a trace. Nothing here is imported by a proof: `auditRoot`
rejects a root that depends on it.
-/

namespace F0.V11.Search
open F0.V11.Compose (compose)

/-- Prints the requests with their standings, at their places in `g`, and then one tab-separated line with the result
and the scope. The certificate has a closed set, or a trace, last state first. The result is 0 only if it wrote one. -/
def searchQ (g : Surface.Graph) (model : String) (limit : Nat) (out : String) : IO UInt32 := do
  let n ← match compose g model with
    | .ok n => pure n
    | .error e => IO.println s!"refused\t{e}"; return 1
  let c ← match readR n.graph model .finite with
    | .ok c => pure c
    | .error e => IO.println s!"unread\t{describe e}"; return 1
  let some scope := n.scope c.steps.context.base.scope | IO.println "unread\tscope"; return 1
  unless n.places c do IO.println "unread\tplaces"; return 1
  unless n.commits model c.steps.context do IO.println "uncommitted"; return 1
  let at_ := fun k => ((n.request k).map occurrenceText).getD "?"
  for (k, s) in c.standings do IO.println s!"request\t{at_ k}\t{standingText s}"
  let done := fun (vs : List V) (f : Option SourceSem.Failure) (line : String) => do
    IO.FS.writeFile out ((Certificate.mk model f vs).toJson.compress ++ "\n")
    IO.println s!"{line}\t{scopeText scope}"
    return (0 : UInt32)
  match exploreR c limit with
  | .closed vs => done vs none s!"safe\t{vs.length}"
  | .state tr f => done tr (some f) s!"state\t{(failureJson f).compress}"
  | .property tr (.stepPropertyFalse i) => done tr none s!"property\tfalse {i}"
  | .property tr (.stepPropertyFault i) => done tr none s!"property\tfault {i}"
  | .refinement tr (.start k) => done tr none s!"start\t{at_ k}"
  | .refinement tr (.step k) => done tr none s!"step\t{at_ k}"
  | .hidden tr => IO.println s!"hidden\t{tr.length}"; return 1
  | .gap why => IO.println s!"gap\t{why}"; return 1
  | .large k => IO.println s!"large\t{k}"; return 1

/-- `search <graph> <model> <limit> <certificate>` does this for an exported graph. -/
def mainQ (args : List String) : IO UInt32 := do
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate")
  searchQ (← graphFile graph) model limit.toNat! out

end F0.V11.Search
