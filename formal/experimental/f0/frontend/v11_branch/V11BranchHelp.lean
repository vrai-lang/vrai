import V11BranchQuote
import CanonicalQuote
import BranchStatementV11

/-!
# What the theorems about the models share

How a property reads with the names of the source, and the three steps of a proof. This is notation: each step is a theorem
of `V11BranchCert` that the kernel applies.
-/

namespace F0.V11.BranchHelp
open BranchStatementV11

/-- What `answers` says of every property. -/
def askedOf (g : Surface.Graph) (m : String) : List (Occurrence × AskedT) :=
  match answers g m with
  | .ok (_, as) => as.map (·.brief)
  | .error _ => []

def named {α β} (f : α → β) : Branch α → Branch β
  | .atom a => .atom (f a)
  | .not p => .not (named f p)
  | .and p q => .and (named f p) (named f q)
  | .or p q => .or (named f p) (named f q)
  | .implies p q => .implies (named f p) (named f q)
  | .possibly p => .possibly (named f p)
  | .alwaysBranch p => .alwaysBranch (named f p)
  | .inevitably p => .inevitably (named f p)
  | .potentiallyAlways p => .potentiallyAlways (named f p)
  | .possiblyNext p => .possiblyNext (named f p)
  | .possiblyWithin k p => .possiblyWithin k (named f p)
  | .alwaysWithin k p => .alwaysWithin k (named f p)
  | .inevitablyWithin k p => .inevitablyWithin k (named f p)

/-- What each judged property asks, with the names of the functions that its atoms run. -/
def said (g : Surface.Graph) (m : String) : List (Occurrence × Branch String) :=
  match prepare g m, branched g m with
  | .ok (plan, _), .ok js => match scene plan m with
    | .ok (env, _, _) => js.map fun j => (j.at_, named (fun i => match env.funcs[i]? with
      | some f => f.owner ++ "::" ++ f.item.name.text
      | none => "inline") j.form)
    | _ => []
  | _, _ => []

/-- The states, the starts and the steps are safe, by the check of the older lanes. -/
macro "states% " bound:term:max all:term:max : term =>
  `(closedP (all := $all) (boundP_of_boundW $bound) ⟨rfl, rfl⟩ kernel_rfl% (show clean _ _ _ = true from kernel_rfl%)
    kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%))

/-- And then one more property by its certificate. -/
macro "and% " bound:term:max all:term:max older:term:max x:term:max : term =>
  `(holdsW (all := $all) (x := $x) $bound $older kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%)

/-- Or one property fails. -/
macro "fails% " bound:term:max all:term:max safe:term:max x:term:max : term =>
  `(violationW (all := $all) (x := $x) $bound $safe kernel_rfl% (show clean _ _ _ = true from kernel_rfl%) kernel_rfl%)

/-- A value of an enumeration in a state with one field. -/
def phase (k : Nat) : V := .con 0 [.con k []]

end F0.V11.BranchHelp
