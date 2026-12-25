import V11LinkImports
import V11ComposeSearch

/-!
# Untrusted search for sources with imports

Explores the normal form of the one file, as `V11ComposeSearch` does. Nothing here is imported by a proof:
`auditRoot` rejects a root that depends on it.
-/

namespace F0.V11.Search
open F0.V11.Import (Origin)

/-- An origin as `file model position`, or the declaration or the `use` that gives a value. -/
def originText : Origin → String
  | .entry file model k => s!"{file} {model}.{k}"
  | .value p => s!"{p.file} {p.index}"
  | .given p k => s!"{p.file} {p.index}.{k}"

/-- `search <graph> <model> <limit> <certificate>`. The places in the result are those of the flat model. Before it,
one line for each entry of that model has its place in the source. -/
def mainI (args : List String) : IO UInt32 := do
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate")
  match Import.flatten (← graphFile graph) model with
  | .error e => IO.println s!"refused\timports: {e}"; return 1
  | .ok n =>
    for (o, i) in n.origins.zipIdx do IO.println s!"origin\t{i}\t{originText o}"
    searchQ n.graph model limit.toNat! out

end F0.V11.Search
