import RenameSource
import V11OrbitQuote

namespace F0.V11
open Lean Elab Term

/-- Just a proposed label. Rename.check compares it to the entire setting. -/
elab "groupings% " path:str model:str : term => do
  match Rename.read (← graphFile path.getString) model.getString with
  | .ok (_, fs) => return toExpr (fs.map Prod.fst)
  | .error e => throwError "{e}"

end F0.V11
