import QCheck
import SymHint

/-! Untrusted. Infer the shape of a symbolic state from the source type and
one start. The kernel checks membership for every start and every landing. -/
open F0.V11 F0.V11.Sym F0.V11.Sym.Make F0.V11.QInd

def main (args : List String) : IO Unit := do
  let [file, model, out] := args | throw (.userError "usage: graph model out")
  let g ← graphFile file
  let .ok ctx := readB g model | throw (.userError "no behavior reading")
  let .ok all := behaviors g model | throw (.userError "no properties")
  let some start := ctx.program.starts.head? | throw (.userError "no start")
  let options : Options := {}
  let .ok (env, ty) := Make.stateType g model | throw (.userError "no state type")
  let .ok (s, sk) := (skeleton env options.cap options.span options.seq options.ints ty start "s").run {} |
    throw (.userError "no symbolic shape")
  let b : Box := ⟨s, ⟨sk.doms.toList, sk.facts.toList⟩⟩
  let p := ctx.program
  let f := ctx.temporal.fairness
  let js := b.next p
  IO.FS.writeFile out (Lean.Json.mkObj [("shape", enc s), ("dom", enc b.dom)]).compress
  IO.println s!"jobs\t{js.length}\t{(b.fairJobs f).length}"
  for a in all.answers do
    let k := a.query.at_
    let some (_, j) := QInd.read g model k | continue
    if b.check p f j then IO.println s!"candidate\t{k.position}\t{k.index}"
    else IO.println s!"open\t{k.position}\t{k.index}"
