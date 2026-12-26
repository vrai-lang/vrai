import V11ProbQuote
import V11BranchHelp
import ProbStatementV11

/-!
# What the theorems about the models share

How a question reads with the names of the source, and the steps of a proof. This is notation: each step is a theorem of
`V11ProbCert` that the kernel applies.
-/

namespace F0.V11.ProbHelp

/-- What each judged property asks, with the name of the function that is its goal. -/
def asks (g : Surface.Graph) (m : String) : List (Occurrence × Question × String) :=
  match prepare g m, questions g m with
  | .ok (plan, _), .ok js => match scene plan m with
    | .ok (env, _, _) => js.map fun j => (j.at_, j.ask, match env.funcs[j.goal]? with
      | some f => f.owner ++ "::" ++ f.item.name.text
      | none => "inline")
    | _ => []
  | _, _ => []

/-- The states, the starts and the steps are safe, by the check of the older lanes. -/
macro "safe% " bound:term:max all:term:max : term =>
  `((safeD_nil $bound).mpr (closedP (all := $all) (boundP_of_boundW (boundW_of_boundD $bound)) ⟨rfl, rfl⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)))

/-- And then one more property by its certificate. -/
macro "yes% " bound:term:max all:term:max older:term:max x:term:max : term =>
  `(holdsD (all := $all) (x := $x) $bound $older kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%)

/-- Or one property fails. -/
macro "no% " bound:term:max all:term:max safe:term:max x:term:max : term =>
  `(violationD (all := $all) (x := $x) $bound (safeP_of_safeD $safe) kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%)

end F0.V11.ProbHelp
