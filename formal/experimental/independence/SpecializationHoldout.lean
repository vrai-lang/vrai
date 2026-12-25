import SpecializationDerivation

/-! A second declaration with unrelated names, a Boolean expression in
guard position, an empty block and unrelated result layouts. Source literal
values and block spans are universally quantified. -/
namespace Independence.Selector
open Surface Cases Source F0029.Raw.Provider.Controls

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option cbv.warning false
attribute [local cbv_opaque] Std.HashMap.insertIfNew
attribute [local cbv_eval] Independence.lookupNew fnNat fnInt fnBool fnSeq fnSet
  branchRule pathRule boolRule blockRule

def held (flag : Bool) (span : Span) : Decl :=
  let guard := F0029.Raw.branch (refAt "use" 2) (.mk (.bool flag) (atPos 3))
    (.mk (.bool false) (atPos 4)) span (atPos 5)
  let lhs := Expr.mk (.block (.mk [] (refAt "left" 6) span)) (atPos 7)
  {method := "pick", params := [("left",.var),("use",.fixed .bool),("right",.var)],
   tail := F0029.Raw.branch guard lhs (refAt "right" 8) span (atPos 1)}

def mixed (a : Bool) : Arg := if a then .bool else .setNat

theorem heldRecorded (flag : Bool) (span : Span) : Recorded (held flag span) mixed := by
  apply ofReduction
  intro log
  cbv <;> simp only [eq_self,and_self]

end Independence.Selector
