import LeafGraphs

namespace B1.V1.Leaf.Controls
open Surface F0029 Strict
open Flat.Controls (ref)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
set_option pp.maxSteps 80

-- Only source syntax differs. Compute the static entries against the
-- original source frame and production plan, including parameter spans.
local macro "static_entry" : tactic => `(tactic|
  (refine ⟨⟨?_,Option.isSome_iff_exists.mp (by decide +kernel),?_,?_,?_,?_,?_,?_,?_⟩,
     ?_,?_,by decide +kernel,?_,?_,?_⟩
   all_goals try rfl'))

theorem minStatic : Static die := by
  static_entry
  exact .tail (.cond (.lt (.path _ _ _) (.path _ _ _)) (.path _ _ _) (.path _ _ _))

theorem speedStatic : Static fan := by
  static_entry
  exact .bind (.cond (.path _ _ _) (.path _ _ _) (.path _ _ _)) (.path _ _ _)

theorem firstStatic : Static firstArg := by
  static_entry
  exact .tail (.path _ _ _)

theorem secondStatic : Static secondArg := by
  static_entry
  exact .tail (.path _ _ _)

def pair := [ref "x",ref "y"]
def triple := ref "b" :: pair

local macro "actual" h:term : tactic => `(tactic|
  (apply Inputs.cons (n := 127)
   all_goals first | exact $h | rfl | skip
   all_goals try rfl))

theorem minimum : Tested die pair := by
  refine (exercise (es := pair) (qs := [leaf,leaf]) minStatic ?_ (by decide +kernel)).2
  actual (.path _ _ _)
  actual (.path _ _ _)
  exact .nil

theorem speed : Tested fan triple := by
  refine (exercise (es := triple) (qs := [leaf,leaf,leaf]) speedStatic ?_ (by decide +kernel)).2
  actual (.path _ _ _)
  actual (.path _ _ _)
  actual (.path _ _ _)
  exact .nil

def zero : Expr := .mk (.int 0) default
def one : Expr := .mk (.int 1) default
def top : Expr := .mk (.int 9223372036854775807) default
def sub (a b : Expr) : Expr := .mk (.binary .sub a b) default
def overflow := sub top (sub zero one)
def guarded := Flat.branch (ref "b") overflow (ref "x") default default default default
def charge := node [leaf,node [leaf,leaf]]

theorem shadow : Tested secondArg [zero,ref "x"] := by
  refine (exercise (es := [zero,ref "x"]) (qs := [leaf,leaf]) secondStatic ?_
    (by decide +kernel)).2
  actual (.int _ _)
  actual (.path _ _ _)
  exact .nil

-- This argument faults for every caller. The call still has a visit
-- result and full inference evidence in every aligned context.
theorem unused : Tested firstArg [zero,overflow] := by
  refine (exercise (es := [zero,overflow]) (qs := [leaf,charge]) firstStatic ?_
    (by decide +kernel)).2
  actual (.int _ _)
  actual (.sub (.int _ _) (.sub (.int _ _) (.int _ _)))
  exact .nil

theorem masked : Tested firstArg [zero,guarded] := by
  refine (exercise (es := [zero,guarded]) (qs := [leaf,Flat.price leaf charge leaf]) firstStatic ?_
    (by decide +kernel)).2
  actual (.int _ _)
  actual (.cond (.path _ _ _) (.sub (.int _ _) (.sub (.int _ _) (.int _ _))) (.path _ _ _))
  exact .nil

end B1.V1.Leaf.Controls
