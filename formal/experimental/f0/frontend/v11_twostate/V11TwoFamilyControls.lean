import V11TwoQuote
import CanonicalQuote

namespace F0.V11.FamilyControls
set_option Elab.async false
set_option maxRecDepth 65536

def source : Surface.Graph := inputGraph% "families.json"
def strong : TwoContext := familyTwo% "families.json" "recurrent"
def weak : TwoContext := familyTwo% "families.json" "intermittent"
def missing : TwoContext := familyTwo% "families.json" "missing"
def states : Tree := tree% "recurrent.cert.json"
def parts : List Proof := proofs% "recurrent.cert.json" "3.2"
def cycle : Loop V := lasso% "intermittent.cert.json" "3.2"
def stopped : Loop V := lasso% "missing.cert.json" "3.1"

theorem older_open : (two% "families.json" "recurrent").judged = [] := kernel_rfl%

theorem recurrent : FamilyTwoHolds source "recurrent" ⟨3, 2⟩ := by
  have starts : strong.base.starts.all states.has = true := kernel_rfl%
  have body : clean strong.base states states = true := kernel_rfl%
  exact ⟨strong, kernel_rfl%, provesTwo_sound (ps := parts) (reached_mem starts body) kernel_rfl%⟩

theorem intermittent : FamilyTwoRefuted source "intermittent" ⟨3, 2⟩ cycle :=
  ⟨weak, kernel_rfl%, brokenTwo_sound kernel_rfl%⟩

theorem omitted_instance : FamilyTwoRefuted source "missing" ⟨3, 1⟩ stopped :=
  ⟨missing, kernel_rfl%, brokenTwo_sound kernel_rfl%⟩

-- The behavior reader now owns the state-only binder.
theorem strong_repeats :
    proves strong.temporal ⟨3, 0⟩ states (proof% "recurrent.cert.json" "3.0") = true := kernel_rfl%
theorem weak_skips :
    brokenT weak.temporal ⟨3, 0⟩ (lasso% "intermittent.cert.json" "3.0") = true := kernel_rfl%
theorem missing_stops :
    brokenT missing.temporal ⟨3, 0⟩ (lasso% "missing.cert.json" "3.0") = true := kernel_rfl%

theorem strong_progress :
    provesTwo strong ⟨3, 1⟩ states (proofs% "recurrent.cert.json" "3.1") = true := kernel_rfl%

theorem weak_progress :
    provesTwo weak ⟨3, 1⟩ states (proofs% "intermittent.cert.json" "3.1") = true := kernel_rfl%

theorem last_hour_needed :
    brokenTwo missing ⟨3, 2⟩ (lasso% "missing.cert.json" "3.2") = true := kernel_rfl%

theorem cycle_unfair : brokenTwo strong ⟨3, 2⟩ cycle = false := kernel_rfl%
theorem stutter_unfair : brokenTwo strong ⟨3, 1⟩ stopped = false := kernel_rfl%
theorem strength_matters : provesTwo weak ⟨3, 2⟩ states parts = false := kernel_rfl%
theorem last_instance_matters : provesTwo missing ⟨3, 2⟩ states parts = false := kernel_rfl%
theorem watched_open : (familyTwo% "families.json" "watched").judged = [] := kernel_rfl%
theorem vacant_open : (familyTwo% "families.json" "vacant").judged = [] := kernel_rfl%

end F0.V11.FamilyControls
