import ProgressRead
import SymEdge
import ProgressStatementV11

/-!
# The eventualities of a source, without a list of its starts

`TemporalStatementV11` is about what `readT` gives for a source, and `readT` runs `init`. That does not take a list of
the starts. `init` runs through, by the certificate for the starts, so `readT` gives the program with **some** starts, and
`safeT` proves a property for whichever these are. The step properties come with their own table, as in `Sym.safeS`.

The other direction is for the controls. `withheld` takes one fair behavior that breaks one property, and then the
source has no claim of `ProgressStatementV11` at all, and no `Full` one of `TemporalStatementV11`.
-/

namespace F0.V11.Progress
open F0.Canonical (Coverage)
open F0.V11.Sym F0.V11.Loads

/-! ## The fairness and the properties of the source -/

theorem asks_answers {g m f js} (h : asks g m = some (f, js)) :
    ∃ as, answers g m = .ok (f, as) ∧ as.filterMap (·.judged) = js := by
  unfold asks at h
  split at h
  · rename_i f' as all
    split at h
    · cases h
      exact ⟨as, all, rfl⟩
    · cases h
  · cases h

/-- What `readT` gives: what `readR` does, and the fairness and the properties that the kernel found in the source. -/
theorem boundT {g m scope r f js} (refined : BoundR g m .finite scope r) (asked : asks g m = some (f, js)) :
    ∃ standings, BoundT g m scope ⟨r, f, standings, js⟩ := by
  obtain ⟨as, all, rfl⟩ := asks_answers asked
  exact ⟨as.map (·.brief), by simp only [readT, refined.1, all], refined.2⟩

/-! ## Every property holds -/

/-- **The binding.** The states are safe and the steps satisfy their properties, by the certificates of `Sym.safeS`. If
each property of the source holds of the program with any starts that `init` can give, all of them hold of the source.
The certificates and both hints are untrusted, and the starts of `c` and of the table are placeholders. -/
theorem safeT {g m scope i f js} {c : Context} {e : Judged} (h : Hint) {frames cert pick subs t}
    (around : AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true)
    (h' : Hint) {frames' cert' pick' subs' u} (table : AroundS g m e)
    (number : numbered 0 e.setting.names e.preds = some e.properties)
    (first : startCheck e.states h' e.place frames' cert' pick' subs' = true)
    (linked : h.steps = e.table.prog) (edges : edgeCheck c h e.properties u = true)
    (free : RefineFree g m) (asked : asks g m = some (f, js))
    (each : ∀ raw, (startAt c raw).Safe → (∀ v, (startAt c raw).Within v → h.Inv (tables c.base.prog h) v) →
      ∀ j ∈ js, Holds (startAt c raw).base f j) : SafeT g m scope (js.map (·.at_)) := by
  obtain ⟨raw, _, _, bound, safe, inside⟩ := Sym.covers h around same starts body
  obtain ⟨raw', ran, some_, _⟩ := init_sound first
  have steps := Sym.boundS bound table number ran some_
  obtain ⟨standings, read⟩ := boundT ⟨readR_free free steps.1 .finite, steps.2⟩ asked
  refine safeT_of_safeR read
    ((safeR_free free).mpr (Sym.safeS h around same starts body h' table number first linked edges)) fun k mem => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp mem
  exact ⟨j, hj, rfl, holds_iff.mpr (each raw safe inside j hj)⟩

/-! ## One property fails -/

section
variable {g : Surface.Graph} {m : String} {scope : Coverage} {c : Context} {f : Fairness} {js : List JudgedT}
  {j : JudgedT} {σ : Nat → V} (bound : BoundC g m scope c) (asked : asks g m = some (f, js)) (mem : j ∈ js)
  (behaves : c.base.Behaves σ) (fair : f.Fair σ) (fails : ¬ j.Sat σ)
include bound asked mem behaves fair fails

/-- The property at this place does not hold. This needs no proof about the steps of the model. -/
theorem unheld {scope' ks} (k : j.at_ ∈ ks) : ¬ SafeT g m scope' ks := by
  rintro ⟨⟨r, f', standings, js'⟩, b, _, holds⟩
  obtain ⟨as, all, rfl⟩ := asks_answers asked
  obtain ⟨read, as', all', _, judged⟩ := readT_parts b.1
  cases all.symm.trans all'
  dsimp only at judged read
  subst judged
  have ctx : r.steps.context = c := Except.ok.inj ((readS_context (readR_steps read)).symm.trans bound.1)
  obtain ⟨j', hj', place, h⟩ := holds _ k
  cases judged_unique b.1 hj' mem place
  exact fails (h.sat σ (show r.steps.context.base.Behaves σ from ctx ▸ behaves) fair)

/-- **Withheld.** There is no claim of progress for the source, under any description. If it has another property too,
no temporal claim is `Full`, whatever its outcome is. -/
theorem withheld :
    (∀ scope ks ps rs pending asked fs, ¬ ProgressStatementV11.Claim g m scope ks ps rs pending asked fs) ∧
    (2 ≤ js.length → ∀ ks ps rs pending asked out, ¬ TemporalStatementV11.Claim g m .Full ks ps rs pending asked out) := by
  obtain ⟨as, all, judged⟩ := asks_answers asked
  have named : ∀ {plan filters scope ks ps rs pending asked out scope' hs},
      TemporalStatementV11.Describes g m scope ks ps rs pending asked out plan filters → SafeT g m scope' hs →
      j.at_ ∈ asked.map (·.1) := by
    intro _ _ _ _ _ _ _ _ _ _ _ d ⟨t, b, _⟩
    obtain ⟨_, as', all', _, judged'⟩ := readT_parts b.1
    cases all.symm.trans all'
    exact List.mem_map.mpr ⟨_, TemporalStatementV11.judged_selected d b.1 (judged' ▸ judged ▸ mem), rfl⟩
  constructor
  · rintro _ _ _ _ _ _ _ ⟨_, ⟨_, _, d, v⟩, _⟩
    exact unheld bound asked mem behaves fair fails (named d v) v
  · intro two ks ps rs pending asked' out h
    obtain ⟨decided, _⟩ := TemporalStatementV11.recover_full h
    obtain ⟨plan, filters, d, v⟩ := h
    have distinct := TemporalStatementV11.claim_distinct d
    have long : 2 ≤ asked'.length := by
      obtain ⟨_, as', all', rfl⟩ := d.properties
      cases all.symm.trans all'
      have := List.length_filterMap_le (fun a : Answer => a.judged) as
      rw [judged] at this
      simp only [List.length_map]
      omega
    match asked', long with
    | a :: b :: _, _ =>
      have da := decided a (by simp)
      have db := decided b (by simp)
      cases out with
      | states => simp [TemporalStatementV11.Outcome.decides] at da
      | refuted k l =>
        simp only [TemporalStatementV11.Outcome.decides, decide_eq_true_eq] at da db
        simp [da, db] at distinct
      | holds hs =>
        obtain ⟨x, hx, e⟩ := List.mem_map.mp (named d v)
        have := decided x hx
        simp only [TemporalStatementV11.Outcome.decides, decide_eq_true_eq] at this
        exact unheld bound asked mem behaves fair fails (e ▸ this) v

end

end F0.V11.Progress
