import OddsCheck

/-!
For every finite nonempty ordered list of resolved qualitative reachability
questions (including repeated predicates), any nonempty list of starts, and
any one bound program with a checked finite graph cover, successful replay
gives one existing semantic verdict per occurrence. The questions may fail
independently. This does not prove an every-size result for a parameterized
system, existence of certificates, or a joint source-level Full claim.
-/

namespace F0.V11.Compiled.OddsMany

open ProbStatementV11 (Outcome Verdict)
open Surface (Graph)
open F0.Canonical (Coverage)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

structure Label where
  place : Occurrence
  quantifier : Question
  goal : Nat
  deriving DecidableEq

def label (j : JudgedD) : Label := ⟨j.at_, j.ask, j.goal⟩

/-- The caller supplies no per-question graph, program or cover. -/
structure Evidence where
  tag : Label
  ranks : Odds
  loss : Option V

def Evidence.onCover (e : Evidence) (t : Tree) : OddsEvidence :=
  ⟨t, e.ranks, e.loss⟩

structure Entry where
  tag : Label
  out : Outcome

def Entry.Valid (g : Graph) (m : String) (scope : Coverage) (a : Entry) : Prop :=
  Verdict g m scope a.out ∧
    (a.out = .holds [a.tag.place] ∨ ∃ v, a.out = .refuted a.tag.place v)

/-- The source key selects the actual goal evaluator in c, even when two
questions use the same operator and goal. Two ends must coincide. -/
def walk (c : ProbContext) (t : Tree) (lim : OddsLimits) :
    List JudgedD → List Evidence → Option (List Entry)
  | [], [] => some []
  | j :: js, e :: es =>
    if e.tag = label j then
      match limitsD c.base lim (e.onCover t) with
      | .error _ => none
      | .ok _ =>
        if replayOdds c j.at_ (e.onCover t) = true then
          match walk c t lim js es with
          | none => none
          | some rest => some (⟨label j, oddsOutcome j.at_ (e.onCover t)⟩ :: rest)
        else none
    else none
  | _, _ => none

abbrev Free (c : ProbContext) : Prop :=
  c.older.older.older.refined.steps.context.constraints = [] ∧
  c.older.older.older.refined.steps.properties = []

/-- The induction holds for every suffix with the original c and t.
In particular, neither a failure nor a repeated question ends a report. -/
theorem walk_sound {g m scope c t lim} (bound : BoundD g m scope c)
    (free : Free c) (cover : checkCoverD c t = none) (js : List JudgedD)
    {es rows} (ok : walk c t lim js es = some rows) :
    es.map Evidence.tag = js.map label ∧ rows.map Entry.tag = js.map label ∧
    ∀ a ∈ rows, a.Valid g m scope := by
  induction js generalizing es rows with
  | nil =>
    cases es with
    | nil => simp only [walk, Option.some.injEq] at ok; subst rows; simp
    | cons => simp [walk] at ok
  | cons j js ih =>
    cases es with
    | nil => simp [walk] at ok
    | cons e es =>
      simp only [walk] at ok
      split at ok <;> try contradiction
      rename_i tag
      split at ok <;> try contradiction
      split at ok <;> try contradiction
      rename_i replay
      split at ok <;> try contradiction
      rename_i rest tail
      cases ok
      obtain ⟨tags, keys, sound⟩ := ih tail
      refine ⟨by rw [List.map_cons, List.map_cons, tag, tags],
        by rw [List.map_cons, List.map_cons, keys], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | later
      · refine ⟨replayOdds_sound bound free cover replay, ?_⟩
        cases h : (e.onCover t).failingStart <;> simp [oddsOutcome, h, label]
      · exact sound a later

/-- Pointwise admissible proposals suffice, without requiring that every
answer have the same sign. This is conditional on evidence, not search. -/
theorem walk_complete {c : ProbContext} {t lim} (pick : JudgedD → Evidence)
    (js : List JudgedD) (good : ∀ j ∈ js, (pick j).tag = label j ∧
      limitsD c.base lim ((pick j).onCover t) = .ok () ∧
      replayOdds c j.at_ ((pick j).onCover t) = true) :
    ∃ rows, walk c t lim js (js.map pick) = some rows := by
  induction js with
  | nil => exact ⟨[], rfl⟩
  | cons j js ih =>
    obtain ⟨tag, budget, replay⟩ := good j (by simp)
    obtain ⟨tail, rest⟩ := ih (fun i hi => good i (List.mem_cons_of_mem _ hi))
    exact ⟨⟨label j, oddsOutcome j.at_ ((pick j).onCover t)⟩ :: tail,
      by simp only [List.map_cons, walk, tag, budget, replay, rest, ite_true]⟩

/-- Relate the resolved keys to the entire property listing, independently
of any list supplied in evidence. -/
theorem source_order {g m scope c} (bound : BoundD g m scope c) (ne : c.judged ≠ []) :
    c.judged.map JudgedD.at_ = (askedD g m).map Prod.fst := by
  have read := (readD_parts bound.1).2
  have parts := read
  unfold questions at parts
  split at parts <;> try contradiction
  rename_i old f as plan fs w asks p
  obtain ⟨_, _, _, _, _, _, _, _, _, _, places, _⟩ := questions_reads p asks w read ne
  rw [askedD, asks]
  simpa only [List.map_map, Function.comp_def, Answer.brief] using places

/-- Research relation on a bound context. The model, coverage and free
premises come from BoundD and Free in the theorem below. -/
def report (c : ProbContext) (t : Tree) (lim : OddsLimits) (es : List Evidence) :
    Option (List Entry) :=
  if c.judged.isEmpty || c.base.starts.isEmpty then none
  else match checkCoverD c t with
    | some _ => none
    | none => walk c t lim c.judged es

theorem empty_refused {c : ProbContext} (empty : c.judged = []) (t lim es) :
    report c t lim es = none := by
  simp [report, empty]

theorem report_complete {c : ProbContext} {t lim} (ne : c.judged ≠ [])
    (starts : c.base.starts ≠ []) (cover : checkCoverD c t = none)
    (pick : JudgedD → Evidence) (good : ∀ j ∈ c.judged, (pick j).tag = label j ∧
      limitsD c.base lim ((pick j).onCover t) = .ok () ∧
      replayOdds c j.at_ ((pick j).onCover t) = true) :
    ∃ rows, report c t lim (c.judged.map pick) = some rows := by
  obtain ⟨rows, ok⟩ := walk_complete pick _ good
  exact ⟨rows, by simp [report, List.isEmpty_iff, ne, starts, cover, ok]⟩

structure Sound (g : Graph) (m : String) (scope : Coverage) (c : ProbContext)
    (t : Tree) (es : List Evidence) (rows : List Entry) : Prop where
  cover : checkCoverD c t = none
  starts : c.base.starts ≠ []
  nonempty : c.judged ≠ []
  evidence : es.map Evidence.tag = c.judged.map label
  ordered : rows.map Entry.tag = c.judged.map label
  lengths : es.length = c.judged.length ∧ rows.length = c.judged.length
  complete : rows.map (fun a => a.tag.place) = (askedD g m).map Prod.fst
  distinct : (rows.map (fun a => a.tag.place)).Nodup
  valid : ∀ a ∈ rows, a.Valid g m scope

theorem report_sound {g m scope c t lim es rows} (bound : BoundD g m scope c)
    (free : Free c) (ok : report c t lim es = some rows) :
    Sound g m scope c t es rows := by
  unfold report at ok
  split at ok <;> try contradiction
  rename_i nonempty
  have ne : c.judged ≠ [] := by intro h; simp [h] at nonempty
  have starts : c.base.starts ≠ [] := by intro h; simp [h] at nonempty
  split at ok <;> try contradiction
  rename_i cover
  obtain ⟨tags, keys, sound⟩ := walk_sound bound free cover _ ok
  have places : rows.map (fun a => a.tag.place) = c.judged.map JudgedD.at_ := by
    simpa only [List.map_map, Function.comp_def, label] using congrArg (List.map Label.place) keys
  refine ⟨cover, starts, ne, tags, keys, ⟨?_, ?_⟩, places.trans (source_order bound ne),
    ?_, sound⟩
  · simpa only [List.length_map] using congrArg List.length tags
  · simpa only [List.length_map] using congrArg List.length keys
  · rw [places]
    exact questions_distinct (readD_parts bound.1).2

/-- Same occurrence, same resolved meaning, including its evaluator table. -/
theorem unique_goal {g m scope c} (bound : BoundD g m scope c) {i j}
    (hi : i ∈ c.judged) (hj : j ∈ c.judged) (key : i.at_ = j.at_) : i = j :=
  questions_unique (questions_distinct (readD_parts bound.1).2) hi hj key

/-- Either report may use a different cover, ranks and failing start.
Exchanging the reports gives the other direction. -/
theorem no_conflict {g m scope c t es rows scope' c' t' es' rows' a b k v}
    (left : Sound g m scope c t es rows) (right : Sound g m scope' c' t' es' rows')
    (ha : a ∈ rows) (hb : b ∈ rows') (yes : a.out = .holds [k]) (no : b.out = .refuted k v) :
    False := by
  have pos := (left.valid a ha).1
  have neg := (right.valid b hb).1
  rw [yes] at pos
  rw [no] at neg
  exact exclusiveD (qs := [k]) (k := k) pos (by simp) neg

end F0.V11.Compiled.OddsMany
