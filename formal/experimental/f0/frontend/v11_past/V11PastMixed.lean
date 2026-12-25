import V11PastTargets
import V11TemporalQuote

/-!
# An older property beside ones of the past and by when

No model of the corpus sets both kinds. The models of `controls/mixed.spock` do: `always(p ==> always(p))` is one that
`TemporalStatementV11` judges, and the other two are judged by `V11Past` alone. So `ks` and `ps` of `.holds ks ps` are
both nonempty here. Every result is finite: the tree has each state that the model reaches.
-/

namespace F0.V11.PastMixed
open PastStatementV11 PastTargets
set_option Elab.async false
set_option maxRecDepth 65536

def mixed : Surface.Graph := inputGraph% "mixed.json"

/-! ## kept: all three hold -/

def kept : PastContext := timely% "mixed.json" "kept"

theorem kept_bound : BoundP mixed "kept" kept.base.scope kept := ⟨kernel_rfl%, rfl⟩

def keptStates : Tree := tree% "mixed_kept.cert.json"

theorem kept_starts : kept.base.starts.all keptStates.has = true := kernel_rfl%
theorem kept_steps : Clean kept.base keptStates keptStates := show clean _ _ _ = true from kernel_rfl%

theorem kept_states : SafeP mixed "kept" kept.base.scope [] [] :=
  closedP kept_bound ⟨rfl, rfl⟩ kept_starts kept_steps kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)

/-- The older one, by the older rule. -/
theorem kept_older : SafeT mixed "kept" kept.base.scope [⟨5, 0⟩] :=
  holdsT (p := proof% "mixed_kept.cert.json" "5.0") (boundT_of_boundP kept_bound) (safeT_of_safeP kept_states) kept_starts
    kept_steps kernel_rfl%

/-- **Both kinds at once.** -/
theorem kept_with_older : SafeP mixed "kept" kept.base.scope [⟨5, 0⟩] [⟨5, 1⟩, ⟨5, 2⟩] :=
  holdsP (x := kept% "mixed_kept.cert.json" "5.1") kept_bound
    (holdsP (x := kept% "mixed_kept.cert.json" "5.2") kept_bound ((safeP_nil kept_bound).mpr kept_older) kept_starts
      kept_steps kernel_rfl%) kept_starts kept_steps kernel_rfl%

theorem kept_open : pendingOf mixed "kept" (.holds [⟨5, 0⟩] [⟨5, 1⟩, ⟨5, 2⟩]) = [] := kernel_rfl%

theorem kept_claim : Claim mixed "kept" .Full [] none [] [] (askedOf mixed "kept")
    [(⟨5, 1⟩, .past), (⟨5, 2⟩, .within 2)] (.holds [⟨5, 0⟩] [⟨5, 1⟩, ⟨5, 2⟩]) :=
  kept_open ▸ claim (coverage := kept.base.scope) kernel_rfl% kept_with_older

/-- Without the older one the claim is not full: its entry stays open, and the setting with it. -/
theorem kept_not_full : describes mixed "kept" .Full [] none [] (askedOf mixed "kept")
      [(⟨5, 1⟩, .past), (⟨5, 2⟩, .within 2)] kept.base.scope (.holds [] [⟨5, 1⟩, ⟨5, 2⟩]) = false ∧
    describes mixed "kept" (.Projected ("properties", 5) []) [] none [] (askedOf mixed "kept")
      [(⟨5, 1⟩, .past), (⟨5, 2⟩, .within 2)] kept.base.scope (.holds [] [⟨5, 1⟩, ⟨5, 2⟩]) = true :=
  ⟨kernel_rfl%, kernel_rfl%⟩

/-- Neither reader proves a property of the other one. -/
theorem kept_apart : kept.at_ ⟨5, 0⟩ = none ∧ (kept.older.judged.map (·.at_)) = [⟨5, 0⟩] :=
  ⟨kernel_rfl%, kernel_rfl%⟩

/-! ## fast: the past fails, and the other two stay open -/

def fast : PastContext := timely% "mixed.json" "fast"

theorem fast_bound : BoundP mixed "fast" fast.base.scope fast := ⟨kernel_rfl%, rfl⟩

def fastLasso : Loop V := broken% "mixed_fast.cert.json" "5.1"

theorem fast_fails : ViolationP mixed "fast" fast.base.scope ⟨5, 1⟩ fastLasso :=
  violationP (x := miss% "mixed_fast.cert.json" "5.1") fast_bound kernel_rfl%

theorem fast_open : pendingOf mixed "fast" (.refuted ⟨5, 1⟩ fastLasso) = [] := kernel_rfl%

theorem fast_claim : Claim mixed "fast" (.Projected ("properties", 5) []) [] none [] [] (askedOf mixed "fast")
    [(⟨5, 1⟩, .past), (⟨5, 2⟩, .within 2)] (.refuted ⟨5, 1⟩ fastLasso) :=
  fast_open ▸ claim (coverage := fast.base.scope) kernel_rfl% fast_fails

/-- So no certificate proves it, whatever older properties hold beside it. -/
theorem fast_never (ks ps : List Occurrence) (mem : ⟨5, 1⟩ ∈ ps) : ¬ SafeP mixed "fast" fast.base.scope ks ps :=
  fun safe => exclusiveP safe mem fast_fails

end F0.V11.PastMixed
