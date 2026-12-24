import Verify

namespace Restrictions
open Surface Job

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def restricted (key : String) : Graph :=
  let mark : Span := ⟨42,43⟩
  let entry := ModelEntry.set ⟨key,mark⟩ (.mk (.seq []) mark) mark
  { subject with files := subject.files.map fun u =>
    { u with ast := { items := u.ast.items.map fun
      | .model x => .model (if x.name.text == model then
          { x with entries := x.entries ++ [entry] } else x)
      | i => i } } }

private def refused (key : String) : Bool :=
  match F0.Canonical.read (restricted key) model with
  | .error (.admission why) => why == "restricted: " ++ key
  | _ => false

theorem noFilters : refused "constraints" ∧ refused "step_constraints" := by decide +kernel
#print axioms noFilters

end Restrictions
