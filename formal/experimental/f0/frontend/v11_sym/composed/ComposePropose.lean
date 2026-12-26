import SymHint
import V11LinkImports
import ComposeInduct

/-! Untrusted writer. Both arguments of the ordinary induction writer are
the same model of the normal form. Only source declarations supply predicates. -/

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

def main (args : List String) : IO UInt32 := do
  let path :: model :: out :: settings := args | throw (.userError "expected graph model output settings")
  let opts ← IO.ofExcept (settings.foldlM Options.read {})
  let flat ← IO.ofExcept (Import.flatten (← graphFile path) model)
  let n ← IO.ofExcept (Compose.compose flat.graph model)
  let some s := Composed.subjectOf n model | throw (.userError "cannot load the normal form")
  unless n.commits model s.context do throw (.userError "a step can take an operation back")
  let opts := { opts with edges := s.steps.map (·.position), maps := s.standings.head?.map (·.1.position) }
  writeFor id (fun _ _ _ _ => pure []) n.graph model s.context s.context out opts finiteRequests id
