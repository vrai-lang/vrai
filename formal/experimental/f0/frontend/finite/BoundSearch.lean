import BoundCheck
import ExpandedSearch
import CanonicalQuote

namespace Frontend.BoundFinite
open SourceSem F0.Canonical

def propose (g : Surface.Graph) (m : String) (fuel : Nat) : Except String Finite.Witness := do
  let c ← match read g m with
    | .error (.gap (.frame "match admission")) => throw "canonical match refusal"
    | .error _ => throw "unexpected canonical refusal"
    | .ok c => pure c
  if c.starts.length > fuel then throw "limit: starts"
  let omitted := Expanded.omitted c.plan
  if boundedKeys c then
    let (vs,f) ← Expanded.search c.ctx fuel fuel c.starts (c.starts.map ([·]))
    return ⟨Expanded.policy,omitted,vs,f⟩
  let tr := (search c.ctx fuel c.starts (c.starts.map ([·]))).getD []
  if let v::_ := tr then
    match diagnose c.ctx v with
    | .ok (some f) => return ⟨policy,omitted,tr,some f⟩
    | .gap .fuel => throw "limit: evaluator fuel"
    | .gap gap => throw ("unsupported: " ++ Finite.describe gap)
    | _ => throw "diagnostic drift"
  let states := (explore c.ctx fuel c.starts c.starts).eraseDups
  if states.length > fuel then throw "limit: state count"
  unless closure states c do throw "limit: incomplete exploration"
  return ⟨policy,omitted,states,none⟩

elab "boundCandidate% " model:str fuel:num : term => do
  match propose (← Finite.input) model.getString fuel.getNat with
  | .error reason => throwError "search refused: {reason}"
  | .ok w =>
    IO.FS.writeFile "candidate.json" (Lean.toJson w).compress
    return Lean.toExpr w

end Frontend.BoundFinite
