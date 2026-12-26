import FairRank
import V11FairRefineQuote

namespace F0.V11.FairRank
open Lean Elab Term

/-- Split around a pivot without serializing the whole state table for each part. -/
def pivot (q : V → Bool) : Tree → Bool
  | .leaf => true
  | .node _ v _ => q v

theorem branch {q t} (l : EachState q (t.sub [0])) (v : pivot q t = true)
    (r : EachState q (t.sub [1])) : EachState q t := by
  cases t with
  | leaf => rfl
  | node _ _ _ => exact EachState.node l v r

deriving instance ToExpr for Ranks
deriving instance ToExpr for Evidence

def evidenceOf (doc : Json) : Except String Evidence := do
  let ways ← Map.ofJson Way.ofJson (← doc.getObjVal? "ways")
  let ranks ← (← (← doc.getObjVal? "ranks").getArr?).toList.mapM fun r => do
    let numbers ← Map.ofJson (fromJson? (α := List Nat)) (← r.getObjVal? "numbers")
    let rules ← (← (← r.getObjVal? "rules").getArr?).toList.mapM Empty.ofJson
    return Ranks.mk numbers rules
  return ⟨ways, ranks⟩

elab "evidence% " path:str : term => do
  return toExpr (← IO.ofExcept (evidenceOf (← fileJson path.getString)))

end F0.V11.FairRank
