import Fair
import ProgressBind

/-!
# The two eventualities of `coffee_can`

`Fair` and `Proof` are made by `run.py` for one model of `spock/specs/coffee_can.spock`. `Proof` is what
`v11_sym/prove.py` proves already: the invariant of the states, and that every step satisfies `monotonic_decrease` and
`loop_invariant`. `Fair` has the fairness and the two properties of the source, checked against `answers`.

Of the action `State::next` this file proves one thing by itself, what it gives from a can (`next_gives`). The rank falls
because `monotonic_decrease` holds, and the parity stays because `loop_invariant` does.

`settled` is the claim about the source: nothing is omitted. No start is listed for it, see `ProgressBind`.
-/

set_option Elab.async false
set_option maxRecDepth 65536
open F0.V11 F0.V11.Sym F0.V11.Loads F0.V11.Progress SourceStatementV11

/-! ## The parts of the source that are run

`init` is not among them. -/

def nextActs : List Act := part% context.base.prog.acts.tail
def nextFuncs : List Core := part% context.base.prog.funcs
def stepFuncs : List Core := part% _root_.judged.table.prog.funcs
def cells : Cube := part% hint.cube

theorem nth_tail {α} : ∀ {xs : List α} {i}, nth xs (i + 1) = nth xs.tail i
  | [], _ => rfl
  | _ :: _, _ => rfl

theorem next_acts {i} : nth context.base.prog.acts (i + 1) = nth nextActs i := nth_tail
theorem next_funcs : context.base.prog.funcs = nextFuncs := rfl
theorem next_place : context.base.next = 5 := rfl
theorem step_funcs : _root_.judged.table.prog.funcs = stepFuncs := rfl
theorem step_properties : _root_.judged.properties = [⟨0, "monotonic_decrease", 2⟩, ⟨1, "loop_invariant", 3⟩] := rfl
theorem hint_shape : hint.shape = .con 0 [.cell 0, .cell 1] := rfl
theorem hint_cells : hint.cube = cells := rfl

/-! ## Evaluation on a can -/

/-- A state with `b` black and `w` white beans. -/
def can (b w : Int) : V := .con 0 [.int b, .int w]

/-- What the invariant says. The upper bound is only there so that no sum overflows. -/
def Filled (b w : Int) : Prop := 0 ≤ b ∧ 0 ≤ w ∧ 1 ≤ b + w ∧ b + w ≤ 3000

theorem can_inj {b w b' w'} : can b w = can b' w' ↔ b = b' ∧ w = w' := by simp [can]

theorem fit_small {z : Int} (lo : -4000 ≤ z) (hi : z ≤ 4000) : fit true 64 z = .ok (.int z) := by
  have a : lowest true 64 = -9223372036854775808 := by decide
  have b : highest true 64 = 9223372036854775807 := by decide
  have l : ile (lowest true 64) z = true := ile_iff.mpr (by omega)
  have h : ile z (highest true 64) = true := ile_iff.mpr (by omega)
  simp only [fit, l, h, Bool.and_self, ite_true]

theorem ile_decide {a b : Int} : ile a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, ile_iff, decide_eq_true_iff]

theorem ilt_decide {a b : Int} : ilt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, ilt_iff, decide_eq_true_iff]

theorem same_decide {a b : Int} : V.same (.int a) (.int b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, same_iff, decide_eq_true_iff, V.int.injEq]

theorem same_bool {a b : Bool} : V.same (.bool a) (.bool b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, same_iff, decide_eq_true_iff, V.bool.injEq]

theorem on_bool {α} {b : Bool} {yes no : Unit → α} {f g} :
    onBool (.ok (.bool b)) yes no f g = if b then yes () else no () := by cases b <;> rfl

theorem ev_next {p n env e} : (interp p (n + 1)).ev env e = evalStep p (interp p n) env e := rfl
theorem rn_next {p n env a} : (interp p (n + 1)).rn env a = runStep p (interp p n) env a := rfl

theorem ok_bind {α β} {a : α} {f : α → SourceSem.Res β} : (SourceSem.Res.ok a).bind f = f a := rfl

/-- Unfold the evaluator on a program that is given in full. What stays are the guards, as decidable facts. -/
macro "evaluate" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (discharger := omega) only [$ds,*, can, run, eval, ev_next, rn_next, evalStep, runStep, rnCall, evCall, evals,
      frame, nth, runs, Run.join, Run.after, ok_bind, on_bool, evLocal, apply, opInts, opTwo, opProj, arith, raw, rel,
      evEnabled, fit_small, ile_decide, ilt_decide, same_decide, same_bool, List.map_cons, List.map_nil,
      List.nil_append, List.append_nil, Bool.or_false])

/-- What `next` gives, in its order. -/
def gives (b w : Int) : List V :=
  (if 1 < b + w ∧ 2 ≤ w then [can (b + 1) (w - 2)] else []) ++
  (if 1 < b + w ∧ 2 ≤ b then [can (b - 1) w] else []) ++
  (if 1 < b + w ∧ 1 ≤ b ∧ 1 ≤ w then [can (b - 1) w] else []) ++
  (if b + w = 1 then [can b w] else [])

/-- Unfold `next` of a table on a can, and settle its guards. -/
macro "settle" b:ident w:ident "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  rw [show budget = budget - 24 + 24 from rfl]
  evaluate [$ds,*]
  by_cases one : 1 < $b + $w <;> by_cases two : 2 ≤ $w <;> by_cases black : 2 ≤ $b <;> by_cases some_ : 1 ≤ $b <;>
    by_cases more : 1 ≤ $w <;> by_cases last : $b + $w = 1 <;>
    first
    | (exfalso; omega)
    | simp only [one, two, black, some_, more, last, gives, can, on_bool, Int.lt_irrefl, decide_true, decide_false, ite_true, ite_false,
      Bool.false_eq_true, and_true, and_false, and_self, true_and, false_and, List.nil_append, List.append_nil,
      List.cons_append, Bool.or_false]))

theorem fair_gives {b w} (h : Filled b w) :
    run fairness.table budget [] (.call 5 [.lit (can b w)]) = .done (gives b w) false := by
  obtain ⟨lo, lo', pos, hi⟩ := h
  settle b w [fairness]

theorem next_gives {b w} (h : Filled b w) : context.base.transition (can b w) = .done (gives b w) false := by
  obtain ⟨lo, lo', pos, hi⟩ := h
  unfold Program.transition
  rw [next_place]
  settle b w [next_acts, next_funcs, nextActs, nextFuncs]

theorem one_clause : fairness.clauses = [⟨false, 5⟩] := rfl

/-! ## Enabled above one bean, and at rest there -/

theorem fair_changes {b w} (h : Filled b w) :
    fairness.changes ⟨false, 5⟩ (can b w) = .ok ((gives b w).filter (!(can b w).same ·)) := by
  simp only [Fairness.changes, fair_gives h, Run.whole]

/-- Above one bean a step that takes a bean out is among those that `next` gives. -/
theorem goes_on {b w} (h : Filled b w) (more : 1 < b + w) : ∃ b' w', can b' w' ∈ gives b w ∧ b' + w' < b + w := by
  obtain ⟨lo, lo', _, _⟩ := h
  by_cases two : 2 ≤ w
  · exact ⟨b + 1, w - 2, by simp [gives, more, two], by omega⟩
  · by_cases black : 2 ≤ b
    · exact ⟨b - 1, w, by simp [gives, more, black], by omega⟩
    · exact ⟨b - 1, w, by simp [gives, more, show 1 ≤ b by omega, show 1 ≤ w by omega], by omega⟩

/-- **Above one bean the fair action is enabled.** -/
theorem enabled_above_one {b w} (h : Filled b w) (more : 1 < b + w) : Enabled fairness ⟨false, 5⟩ (can b w) := by
  obtain ⟨b', w', m, less⟩ := goes_on h more
  have m : can b' w' ∈ (gives b w).filter (!(can b w).same ·) := by
    refine List.mem_filter.mpr ⟨m, ?_⟩
    cases e : (can b w).same (can b' w')
    · rfl
    · have := can_inj.mp (same_iff.mp e)
      omega
  unfold Enabled
  rw [fair_changes h]
  cases l : (gives b w).filter (!(can b w).same ·) with
  | nil => rw [l] at m; cases m
  | cons x xs => exact ⟨x, xs, rfl⟩

/-- With one bean left it changes nothing. -/
theorem at_rest {b w} (h : Filled b w) (one : b + w = 1) : fairness.Disabled ⟨false, 5⟩ (can b w) := by
  unfold Fairness.Disabled
  rw [fair_changes h]
  simp [gives, one, same_iff.mpr]

/-! ## The step properties, as facts about beans -/

theorem monotonic {b w b' w'} (h : Filled b w) (h' : Filled b' w') :
    judged.table.holds 2 [can b w, can b' w'] = .ok (decide (b' + w' < b + w)) := by
  obtain ⟨_, _, _, _⟩ := h
  obtain ⟨_, _, _, _⟩ := h'
  unfold Program.holds
  rw [show budget = budget - 24 + 24 from rfl]
  evaluate [step_funcs, stepFuncs]

theorem parity {b w b' w'} (h : Filled b w) (h' : Filled b' w') :
    judged.table.holds 3 [can b w, can b' w'] = .ok (decide (decide (w % 2 = 0) = decide (w' % 2 = 0))) := by
  obtain ⟨_, _, _, _⟩ := h
  obtain ⟨_, _, _, _⟩ := h'
  have r : w.tmod 2 = w % 2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have r' : w'.tmod 2 = w' % 2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have two : isZero 2 = false := by decide
  unfold Program.holds
  rw [show budget = budget - 24 + 24 from rfl]
  evaluate [step_funcs, stepFuncs, two, r, r', Bool.false_eq_true, ite_false]

theorem can_of_inv {v} (h : hint.Inv (tables context.base.prog hint) v) : ∃ b w, v = can b w ∧ Filled b w := by
  obtain ⟨⟨ρ, sat, rfl⟩, _⟩ := h
  rw [hint_cells] at sat
  obtain ⟨doms, facts⟩ := sat
  obtain ⟨b, eb⟩ : ∃ z, ρ 0 = .int z := doms 0 .int rfl
  obtain ⟨w, ew⟩ : ∃ z, ρ 1 = .int z := doms 1 .int rfl
  refine ⟨b, w, ?_, ?_⟩
  · simp only [hint_shape, Sv.inst, insts, eb, ew, can]
  · simp only [cells, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Atom.Holds, Atom.eval,
      tsum, eb, ew, num] at facts
    unfold Filled
    omega

/-! ## The atoms of the properties -/

def ends : JudgedT := eventualities[0]
def colour : JudgedT := eventualities[1]

theorem two_properties : eventualities = [ends, colour] := rfl
theorem ends_form : ends.form = .eventually (.atom 7) := rfl
theorem colour_form : colour.form = .and (.implies (.atom 4) (.eventually (.atom 7)))
    (.implies (.not (.atom 4)) (.eventually (.atom 8))) := rfl

theorem ends_at {b w} (h : Filled b w) : ends.truth 7 (can b w) = .ok (decide (b + w = 1)) := by
  obtain ⟨_, _, _, _⟩ := h
  unfold JudgedT.truth
  rw [show budget = budget - 24 + 24 from rfl]
  evaluate [ends, eventualities, List.getElem_cons_zero]
  by_cases one : b + w = 1 <;> simp [one]

theorem even_at {b w} (h : Filled b w) : colour.truth 4 (can b w) = .ok (decide (w % 2 = 0)) := by
  obtain ⟨_, _, _, _⟩ := h
  have r : w.tmod 2 = w % 2 := Int.tmod_eq_emod_of_nonneg (by omega)
  have two : isZero 2 = false := by decide
  unfold JudgedT.truth
  rw [show budget = budget - 24 + 24 from rfl]
  evaluate [colour, eventualities, List.getElem_cons_zero, List.getElem_cons_succ, two, r, Bool.false_eq_true, ite_false]

theorem black_at {b w} : colour.truth 7 (can b w) = .ok (decide (b = 1 ∧ w = 0)) := by
  unfold JudgedT.truth
  rw [show budget = budget - 24 + 24 from rfl]
  evaluate [colour, eventualities, List.getElem_cons_zero, List.getElem_cons_succ]
  by_cases one : b = 1 <;> simp [one]

theorem white_at {b w} : colour.truth 8 (can b w) = .ok (decide (b = 0 ∧ w = 1)) := by
  unfold JudgedT.truth
  rw [show budget = budget - 24 + 24 from rfl]
  evaluate [colour, eventualities, List.getElem_cons_zero, List.getElem_cons_succ]
  by_cases one : b = 0 <;> simp [one]

/-! ## The program with its starts -/

/-- The program of the source, with these starts. -/
abbrev started (raw : List V) : Program := (startAt context raw).base

/-- The rank: how many beans there are. -/
def beans : V → Nat
  | .con _ [.int b, .int w] => (b + w).toNat
  | _ => 0

/-- What the proof of the states gives for every reached state. -/
structure Known (p : Program) : Prop where
  cans : ∀ v, Reached p v → ∃ b w, v = can b w ∧ Filled b w
  edges : ∀ b w, Reached p (can b w) → ∀ x, x ∈ p.edges (can b w) ↔ x ∈ gives b w
  /-- **Every step that changes the state takes a bean out.** -/
  falls : ∀ b w b' w', Reached p (can b w) → can b' w' ∈ p.edges (can b w) →
    can b' w' = can b w ∨ b' + w' < b + w
  /-- **Every step keeps the parity of the white beans.** -/
  parity : ∀ b w b' w', Reached p (can b w) → can b' w' ∈ p.edges (can b w) → (w % 2 = 0 ↔ w' % 2 = 0)

theorem known {raw} (safe : (startAt context raw).Safe)
    (inside : ∀ v, (startAt context raw).Within v → hint.Inv (tables context.base.prog hint) v) : Known (started raw) := by
  have inv : ∀ v, Reached (started raw) v → hint.Inv (tables context.base.prog hint) v :=
    fun v r => inside v (within_reached rfl r)
  have cans : ∀ v, Reached (started raw) v → ∃ b w, v = can b w ∧ Filled b w := fun v r => can_of_inv (inv v r)
  have filled : ∀ b w, Reached (started raw) (can b w) → Filled b w := by
    intro b w r
    obtain ⟨b', w', e, h⟩ := cans _ r
    obtain ⟨rfl, rfl⟩ := can_inj.mp e
    exact h
  have judge : ∀ b w b' w', Reached (started raw) (can b w) → can b' w' ∈ (started raw).edges (can b w) →
      can b' w' = can b w ∨ ∀ k ∈ judged.properties, judged.table.holds k.pred [can b w, can b' w'] = .ok true :=
    fun b w b' w' r m => judged_step (s := ⟨context, judged.table, some judged.setting, judged.properties⟩)
      (edge_sound (s := ⟨context, judged.table, some judged.setting, judged.properties⟩) rfl kept rfl (inv _ r) _ m)
  refine ⟨cans, fun b w r x => ?_, fun b w b' w' r m => ?_, fun b w b' w' r m => ?_⟩
  · have ok : (started raw).diagnostic (can b w) = .ok none := safe _ r
    unfold Program.diagnostic at ok
    split at ok <;> try contradiction
    rename_i ws f look
    obtain ⟨_, ran⟩ := look_ran look
    have same : (started raw).transition (can b w) = .done (gives b w) false := next_gives (filled b w r)
    cases ran.symm.trans same
    simp only [Program.edges, look, mem_dedup]
  · refine (judge b w b' w' r m).imp id fun all => ?_
    have := all ⟨0, "monotonic_decrease", 2⟩ (by simp [step_properties])
    rw [monotonic (filled b w r) (filled b' w' (.step r m))] at this
    simpa using this
  · rcases judge b w b' w' r m with same | all
    · obtain ⟨_, rfl⟩ := can_inj.mp same
      exact .rfl
    · have := all ⟨1, "loop_invariant", 3⟩ (by simp [step_properties])
      rw [parity (filled b w r) (filled b' w' (.step r m))] at this
      simpa using this

/-! ## Both properties -/

section
variable {p : Program} (k : Known p)
include k

/-- The rule, for any goal that one bean of the right colour satisfies. `J` is what the steps keep. -/
theorem ranked {J Q : V → Prop} (keeps : ∀ v, Reached p v → J v → ∀ w ∈ p.edges v, J w)
    (last : ∀ b w, Filled b w → J (can b w) → b + w = 1 → Q (can b w)) :
    Ranked p fairness ⟨false, 5⟩ (fun v => Reached p v ∧ J v) Q beans := by
  refine .of_changes (by simp [one_clause]) (fun v i no => ?_) (fun v i w m => ⟨.step i.1 m, keeps v i.1 i.2 w m⟩)
    fun v i x m => ?_
  · obtain ⟨b, w, rfl, h⟩ := k.cans v i.1
    refine enabled_above_one h ?_
    have := h.2.2.1
    by_cases one : b + w = 1
    · exact absurd (last b w h i.2 one) no
    · omega
  · obtain ⟨b, w, rfl, h⟩ := k.cans v i.1
    obtain ⟨b', w', rfl, h'⟩ := k.cans x (.step i.1 m)
    refine (k.falls b w b' w' i.1 m).imp id fun less => ?_
    have := h'.2.2.1
    simp only [beans, can]
    omega

theorem goes_fairly {v} (r : Reached p v) : Continues p fairness v := by
  refine continues (I := Reached p) (Q := fun v => ∃ b w, v = can b w ∧ b + w = 1) (rank := beans)
    (fun v r no => ?_) (fun v r q c m => ?_) r
  · obtain ⟨b, w, rfl, h⟩ := k.cans v r
    have pos := h.2.2.1
    have more : 1 < b + w := by
      by_cases one : b + w = 1
      · exact absurd ⟨b, w, rfl, one⟩ no
      · omega
    obtain ⟨b', w', m, less⟩ := goes_on h more
    have edge := (k.edges b w r _).mpr m
    obtain ⟨b'', w'', e, h'⟩ := k.cans _ (.step r edge)
    obtain ⟨rfl, rfl⟩ := can_inj.mp e
    have := h'.2.2.1
    refine ⟨_, edge, .step r edge, ?_⟩
    simp only [beans, can]
    omega
  · obtain ⟨b, w, rfl, one⟩ := q
    obtain ⟨b', w', e, h⟩ := k.cans _ r
    obtain ⟨rfl, rfl⟩ := can_inj.mp e
    rw [one_clause, List.mem_singleton] at m
    subst m
    exact at_rest h one

theorem acts {v} (r : Reached p v) : ∀ c ∈ fairness.clauses, ∃ ws, fairness.changes c v = .ok ws := by
  intro c m
  rw [one_clause, List.mem_singleton] at m
  subst m
  obtain ⟨b, w, rfl, h⟩ := k.cans v r
  exact ⟨_, fair_changes h⟩

/-- **`eventually_terminates`.** -/
theorem ends_holds : Holds p fairness ends := by
  refine ⟨fun v r i m => ?_, fun v r => acts k r, fun v r => goes_fairly k r, fun σ s fair => ?_⟩
  · obtain ⟨b, w, rfl, h⟩ := k.cans v r
    simp only [ends_form, Form.atoms, List.mem_singleton] at m
    subst m
    exact ⟨_, ends_at h⟩
  · have r := ranked k (J := fun _ => True) (Q := fun v => ends.truth 7 v = .ok true) (fun _ _ _ _ _ => trivial)
      fun b w h _ one => by rw [ends_at h]; simp [one]
    unfold JudgedT.Sat
    rw [ends_form]
    exact r.eventually s.2 fair (n := 0) ⟨.start s.1, trivial⟩

/-- **`termination_hypothesis`.** -/
theorem colour_holds : Holds p fairness colour := by
  have keeps : ∀ e : Bool, ∀ v, Reached p v → colour.truth 4 v = .ok e → ∀ x ∈ p.edges v, colour.truth 4 x = .ok e := by
    intro e v r now x m
    obtain ⟨b, w, rfl, h⟩ := k.cans v r
    obtain ⟨b', w', rfl, h'⟩ := k.cans x (.step r m)
    rw [even_at h] at now
    rw [even_at h', ← now, decide_eq_decide.mpr (k.parity b w b' w' r m)]
  refine ⟨fun v r i m => ?_, fun v r => acts k r, fun v r => goes_fairly k r, fun σ s fair => ?_⟩
  · obtain ⟨b, w, rfl, h⟩ := k.cans v r
    simp only [colour_form, Form.atoms, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl
    · exact ⟨_, even_at h⟩
    · exact ⟨_, black_at⟩
    · exact ⟨_, even_at h⟩
    · exact ⟨_, white_at⟩
  · have start : Reached p (σ 0) := .start s.1
    unfold JudgedT.Sat
    rw [colour_form]
    refine ⟨fun even => ?_, fun odd => ?_⟩
    · exact (ranked k (J := fun v => colour.truth 4 v = .ok true) (Q := fun v => colour.truth 7 v = .ok true) (keeps true)
        fun b w h even one => by
          rw [even_at h] at even
          obtain ⟨_, _, _, _⟩ := h
          simp only [SourceSem.Res.ok.injEq, decide_eq_true_eq] at even
          rw [black_at, decide_eq_true (by omega)]).eventually s.2 fair (n := 0) ⟨start, even⟩
    · have odd : colour.truth 4 (σ 0) = .ok false := by
        obtain ⟨b, w, e, h⟩ := k.cans _ start
        simp only [Form.Sat] at odd
        rw [e, even_at h] at odd ⊢
        simpa using odd
      exact (ranked k (J := fun v => colour.truth 4 v = .ok false) (Q := fun v => colour.truth 8 v = .ok true) (keeps false)
        fun b w h odd one => by
          rw [even_at h] at odd
          obtain ⟨_, _, _, _⟩ := h
          simp only [SourceSem.Res.ok.injEq, decide_eq_false_iff_not] at odd
          rw [white_at, decide_eq_true (by omega)]).eventually s.2 fair (n := 0) ⟨start, odd⟩

end

theorem both {p : Program} (k : Known p) : ∀ j ∈ eventualities, Holds p fairness j := by
  intro j m
  rw [two_properties] at m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl
  · exact ends_holds k
  · exact colour_holds k

/-! ## The claim about the source -/

theorem no_requests : RefineFree graph model := show requests graph model = .ok [] from kernel_rfl%

/-- **Both eventualities of the source hold**, of what `readT` gives for it, and so does all that `Proof` says of its
states and steps. -/
theorem progress : SafeT graph model scope (eventualities.map (·.at_)) :=
  safeT hint around same_scope starts steps anything properties numbers table_starts rfl kept no_requests asked_ok
    fun _ safe inside => both (known safe inside)

theorem none_open : ProgressStatementV11.pendingOf graph model
    [(⟨6, 0⟩, .selected [.live]), (⟨6, 1⟩, .selected [.live, .live])] = [] := kernel_rfl%

theorem described : ProgressStatementV11.describes graph model .Full []
    (some ⟨4, ["monotonic_decrease", "loop_invariant"]⟩) []
    [(⟨6, 0⟩, .selected [.live]), (⟨6, 1⟩, .selected [.live, .live])] [⟨false, 5⟩] scope = true := kernel_rfl%

/-- **The claim.** The model is safe, each step satisfies both step properties, and both properties hold under weak
fairness of `next`, the action at place 5. Nothing of the model is omitted. -/
theorem settled : ProgressStatementV11.Claim graph model .Full []
    (some ⟨4, ["monotonic_decrease", "loop_invariant"]⟩) [] []
    [(⟨6, 0⟩, .selected [.live]), (⟨6, 1⟩, .selected [.live, .live])] [⟨false, 5⟩] :=
  none_open ▸ ProgressStatementV11.claim described progress

/-- **No other claim about this source passes**: none with another scope, a constraint, other step properties, a
property less or in another order, or another fairness. -/
theorem only {scope ks ps rs pending asked fs} (h : ProgressStatementV11.Claim graph model scope ks ps rs pending asked fs) :
    scope = .Full ∧ ks = [] ∧ ps = some ⟨4, ["monotonic_decrease", "loop_invariant"]⟩ ∧ rs = [] ∧ pending = [] ∧
      asked = [(⟨6, 0⟩, .selected [.live]), (⟨6, 1⟩, .selected [.live, .live])] ∧ fs = [⟨false, 5⟩] :=
  ProgressStatementV11.claim_fixed h settled
