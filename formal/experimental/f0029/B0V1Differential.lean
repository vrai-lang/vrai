import B0V1Statement
import B0Complete
import Pipeline.Surface.Tr.Reading
import Pipeline.Surface.Verify

/-! Downstream comparison only. The source statement and its construction
    do not import this module. No production success premise is needed. -/
namespace F0029.B0.V1.Differential
open Pipeline Pipeline.Surface
set_option Elab.async false

variable {g : _root_.Surface.Graph} {m : String} {q : Reading}

theorem agreement (plain : Plain g m) (spec : SpecB0 g m q) (room : Within installed q) :
    (ElabSafe (Tr.Frontend.tr g) m ↔ SourceSem.Safe g m) ∧
    (ElabUnsafe (Tr.Frontend.tr g) m ↔ ¬ SourceSem.Safe g m) := by
  obtain ⟨a,_,built⟩ := language_guarantee.complete _ _ _ plain spec (installed_language room)
  have accepted := Tr.tr_meaning_of_accept built.accepted
  have clean : a.full.model.M.plain = true := by
    have h := built.retains.clean.2.2
    unfold NoExtras at h
    repeat cases ‹_ ∧ _›
    assumption
  have eq : Safe a.full.model.M ↔ SourceSem.Safe g m :=
    (safeC_iff_safe clean).symm.trans built.preserves.safeC
  constructor
  · constructor
    · rintro ⟨_,e,_,safe⟩
      cases Except.ok.inj (accepted.symm.trans e)
      exact eq.mp safe
    · exact fun safe => ⟨_,accepted,clean,eq.mpr safe⟩
  · constructor
    · rintro ⟨_,e,_,bad⟩
      cases Except.ok.inj (accepted.symm.trans e)
      exact mt eq.mpr bad
    · exact fun bad => ⟨_,accepted,clean,mt eq.mp bad⟩

theorem production {tag call requests result s}
    (h : Certifies tag g call requests result s) :
    match (generalizing := false) result with
    | .closure _ => ElabSafe (Tr.Frontend.tr g) call.model
    | .invariant .. => ElabUnsafe (Tr.Frontend.tr g) call.model := by
  obtain ⟨_,spec,room,_⟩ := h.selected
  have eq := agreement h.checker spec room
  have v := h.verdict
  unfold Verdict at v
  split at v
  · exact eq.1.mpr v.2.2.2.safe
  · obtain ⟨_,_,_,_,_,_,_,_,_,bad⟩ := v
    exact eq.2.mpr bad
  · contradiction

run_cmd Induction.audit ``agreement
run_cmd Induction.audit ``production
#print axioms agreement
#print axioms production
end F0029.B0.V1.Differential
