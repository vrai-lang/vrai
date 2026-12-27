import V11Search
import V11HandleCert

/-!
# Untrusted search for models with handlers

Explores the normal form and proposes a state set or a trace. Nothing here is imported by a proof:
`auditRoot` rejects a root that depends on it.
-/

namespace F0.V11.Search
open F0.V11.Handle (normalize)

/-- `search <graph> <model> <limit> <certificate>` prints one tab-separated line with the result. It exits with 0
only if it wrote a certificate. -/
def mainH (args : List String) : IO UInt32 := do
  let [graph, model, limit, out] := args | throw (.userError "usage: graph model limit certificate")
  let n ← match normalize (← graphFile graph) model with
    | .ok n => pure n
    | .error e => IO.println s!"refused\t{e}"; return 1
  let c ← match readC n.graph model with
    | .ok c => pure c
    | .error e => IO.println s!"unread\t{describe e}"; return 1
  let some scope := n.scope c.base.scope | IO.println "unread\tscope"; return 1
  unless (n.limits c).isSome do IO.println "unread\tlimits"; return 1
  unless n.commits model c do IO.println "uncommitted"; return 1
  let write := fun (vs : List V) f => IO.FS.writeFile out ((Certificate.mk model f vs).toJson.compress ++ "\n")
  match explore c limit.toNat! with
  | .closed vs => write vs none; IO.println s!"safe\t{vs.length}\t{scopeText scope}"; return 0
  | .failed tr f _ =>
    write tr (some f)
    IO.println s!"violation\t{tr.length}\t{(failureJson f).compress}"
    return 0
  | .hidden tr => IO.println s!"hidden\t{tr.length}"; return 1
  | .gap w _ => IO.println s!"gap\t{gapText w}"; return 1
  | .large k => IO.println s!"large\t{k}"; return 1

end F0.V11.Search
