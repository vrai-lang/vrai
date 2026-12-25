import SpecializationHoldout

/-! A source counterexample. Two different locals are forced onto the same
resolution span. Independent expression spans and successful checking cannot
compensate for the first resolution winning. -/
namespace Independence.Selector
open Surface Cases Source F0029.Raw.Provider.Controls

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option cbv.warning false
attribute [local cbv_opaque] Std.HashMap.insertIfNew
attribute [local cbv_eval] Independence.lookupNew fnNat fnInt fnBool fnSeq fnSet
  branchRule pathRule boolRule blockRule

def aliased : Decl :=
  { held true default with
    tail := F0029.Raw.branch (refAt "use" 2)
      (refAt "left" 3 true) (refAt "right" 4 true) default (atPos 1)}

def mismatch (d : Decl) (a : Bool) : Prop :=
  match (d.batch mixed).check [a], d.profile (mixed a) with
  | .ok s, some p =>
    s.monoRes.get? (p.key,p.unit,99,100) = some (.local_ "left") ∧ ¬ reads p s
  | _, _ => False

theorem collision : mismatch aliased true := by
  cbv <;> simp

theorem rejectAlias : ¬ Recorded aliased mixed := by
  intro h
  obtain ⟨s,run,recorded⟩ := h [true] (fits _)
  obtain ⟨p,hp,record⟩ := recorded true (by simp)
  have bad := collision
  simp only [mismatch,run,hp] at bad
  exact bad.2 ⟨record.source,record.signature,record.writes⟩

end Independence.Selector
