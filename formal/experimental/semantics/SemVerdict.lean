import SemCheck

/-!
# Source verdicts for finite safety outcomes (#581)

Two statements about a selected model, both against the independent semantics only.

* Closure: a state list that holds the starts, is closed under successors and has a clean
  diagnosis at every state proves `Safe`, so every mandatory check holds at every
  reachable state.
* Replay: a reported trace, start first, is a legal start followed by legal steps through
  clean states to a final state whose first failure, in diagnosis priority, is the
  reported one. The failure is explained case by case: a step fault, the lowest faulting
  slot, the lowest false slot, or an enabled deadlock, and the slot is named by its
  shared identity, which tells a generated check from an invariant request.

A replay settles only the failing slot at the final state. The other requests are neither
proved nor refuted by it and stay open.
-/

namespace SourceSem
open Surface

/-! ## Diagnosis, case by case -/

theorem firstIndex_some {p : Pred → Bool} :
    ∀ {k i : Nat} {ps : List Pred}, firstIndex p k ps = some i →
      k ≤ i ∧ (∃ x, ps[i - k]? = some x ∧ p x = true) ∧
        ∀ j, k ≤ j → j < i → ∀ y, ps[j - k]? = some y → p y = false
  | _, _, [], h => by cases h
  | k, i, x :: xs, h => by
    unfold firstIndex at h
    by_cases hx : p x = true
    · simp only [hx, ite_true, Option.some.injEq] at h
      subst h
      refine ⟨Nat.le_refl _, ⟨x, by simp, hx⟩, fun j h1 h2 => absurd h2 (by omega)⟩
    · simp only [hx, Bool.false_eq_true, ite_false] at h
      obtain ⟨hk, ⟨y, hy, py⟩, hb⟩ := firstIndex_some h
      refine ⟨by omega, ⟨y, ?_, py⟩, fun j h1 h2 z hz => ?_⟩
      · have : i - k = (i - (k + 1)) + 1 := by omega
        rw [this]; simpa using hy
      · by_cases hj : j = k
        · subst hj; simp at hz; subst hz; simpa using hx
        · have : j - k = (j - (k + 1)) + 1 := by omega
          rw [this] at hz
          exact hb j (by omega) h2 z (by simpa using hz)

theorem firstIndex_none {p : Pred → Bool} :
    ∀ {k : Nat} {ps : List Pred}, firstIndex p k ps = none → ∀ x ∈ ps, p x = false
  | _, [], _ => by simp
  | k, x :: xs, h => by
    unfold firstIndex at h
    by_cases hx : p x = true
    · simp [hx] at h
    · simp only [hx, Bool.false_eq_true, ite_false] at h
      intro y hy
      cases hy with
      | head => simpa using hx
      | tail _ m => exact firstIndex_none h y m

/-- Why diagnosis gives what it gives at a state. The constructors are the fault priority:
a step fault outranks every slot, a faulting slot outranks every false slot, the lowest
slot of a kind wins, and an enabled deadlock needs every slot to hold. -/
inductive Diagnosis (ctx : Ctx) (v : Val) : Option Failure → Prop where
  | stepFault (ws : List Val) :
      step ctx v = .done ws true → (∀ p ∈ preds ctx v, isGap p = false) →
      Diagnosis ctx v (some .stepFault)
  | predicateFault (ws : List Val) (i : Nat) :
      step ctx v = .done ws false → (∀ p ∈ preds ctx v, isGap p = false) →
      (preds ctx v)[i]? = some (.verdict .faults) →
      (∀ j < i, (preds ctx v)[j]? ≠ some (.verdict .faults)) →
      Diagnosis ctx v (some (.predicateFault i))
  | predicateFalse (ws : List Val) (i : Nat) :
      step ctx v = .done ws false → (∀ p ∈ preds ctx v, isGap p = false) →
      (∀ p ∈ preds ctx v, p ≠ .verdict .faults) →
      (preds ctx v)[i]? = some (.verdict .fails) →
      (∀ j < i, (preds ctx v)[j]? ≠ some (.verdict .fails)) →
      Diagnosis ctx v (some (.predicateFalse i))
  | deadlock :
      step ctx v = .done [] false → (∀ p ∈ preds ctx v, p = .verdict .holds) →
      ctx.frame.deadlock.enabled = true →
      Diagnosis ctx v (some .deadlock)
  | clean (ws : List Val) :
      step ctx v = .done ws false → (∀ p ∈ preds ctx v, p = .verdict .holds) →
      ¬ (ctx.frame.deadlock.enabled = true ∧ ws = []) →
      Diagnosis ctx v none

theorem holds_of {p : Pred} (g : isGap p = false) (f1 : p ≠ .verdict .faults)
    (f2 : p ≠ .verdict .fails) : p = .verdict .holds := by
  cases p with
  | gap _ => simp [isGap] at g
  | verdict v => cases v <;> simp_all

/-- Every verdict diagnosis gives is explained by exactly the case it names. -/
theorem diagnose_explains {ctx : Ctx} {v : Val} {r : Option Failure}
    (h : diagnose ctx v = .ok r) : Diagnosis ctx v r := by
  unfold diagnose at h
  cases hs : step ctx v with
  | gap g => rw [hs] at h; cases h
  | done ws fault =>
    rw [hs] at h
    dsimp only at h
    cases hg : (preds ctx v).find? isGap with
    | some q =>
      cases q with
      | gap g => rw [hg] at h; cases h
      | verdict x => have := List.find?_some hg; simp [isGap] at this
    | none =>
      rw [hg] at h
      have ng : ∀ p ∈ preds ctx v, isGap p = false := fun p m => by
        simpa using List.find?_eq_none.mp hg p m
      cases fault with
      | true =>
        simp only [ite_true] at h
        cases h
        exact .stepFault ws hs ng
      | false =>
        simp only [Bool.false_eq_true, ite_false] at h
        cases hi : firstIndex (· == .verdict .faults) 0 (preds ctx v) with
        | some i =>
          rw [hi] at h
          cases h
          obtain ⟨-, ⟨x, hx, px⟩, hb⟩ := firstIndex_some hi
          simp only [beq_iff_eq] at px
          subst px
          refine .predicateFault ws i hs ng (by simpa using hx) fun j hj e => ?_
          have := hb j (Nat.zero_le _) hj _ (by simpa using e)
          simp at this
        | none =>
          rw [hi] at h
          have nf := firstIndex_none hi
          cases hi' : firstIndex (· == .verdict .fails) 0 (preds ctx v) with
          | some i =>
            rw [hi'] at h
            cases h
            obtain ⟨-, ⟨x, hx, px⟩, hb⟩ := firstIndex_some hi'
            simp only [beq_iff_eq] at px
            subst px
            refine .predicateFalse ws i hs ng (fun p m e => by simpa [e] using nf p m)
              (by simpa using hx) fun j hj e => ?_
            have := hb j (Nat.zero_le _) hj _ (by simpa using e)
            simp at this
          | none =>
            rw [hi'] at h
            have nf' := firstIndex_none hi'
            have all : ∀ p ∈ preds ctx v, p = .verdict .holds := fun p m =>
              holds_of (ng p m) (fun e => by simpa [e] using nf p m)
                (fun e => by simpa [e] using nf' p m)
            by_cases hd : ctx.frame.deadlock.enabled = true ∧ ws = []
            · rw [ite_eq_left hd] at h
              cases h
              obtain ⟨he, hw⟩ := hd
              subst hw
              exact .deadlock hs all he
            · rw [ite_eq_right hd] at h
              cases h
              exact .clean ws hs all hd

/-! ## Closure -/

/-- A finite certificate checked against the semantics: it holds the starts, every
successor of a member is a member, and every member diagnoses clean. -/
structure Closure (ctx : Ctx) (starts S : List Val) : Prop where
  starts : ∀ v ∈ starts, v ∈ S
  closed : ∀ v ∈ S, ∀ w ∈ successors ctx v, w ∈ S
  clean : ∀ v ∈ S, diagnose ctx v = .ok none

theorem closedSafe_closure {ctx : Ctx} {starts S : List Val}
    (h : closedSafe ctx starts S = true) : Closure ctx starts S := by
  simp only [closedSafe, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun v m => (h.2 v m).1, fun v m => (h.2 v m).2⟩

/-- Closure proves every mandatory check at every reachable state: no step fault, every
predicate slot holds, and no enabled deadlock. -/
theorem closure_checks {ctx : Ctx} {starts S : List Val} (c : Closure ctx starts S)
    {v : Val} (r : Reachable ctx starts v) :
    ∃ ws, step ctx v = .done ws false ∧ (∀ p ∈ preds ctx v, p = .verdict .holds) ∧
      ¬ (ctx.frame.deadlock.enabled = true ∧ ws = []) := by
  have := diagnose_explains (c.clean v (reachable_mem c.starts c.closed r))
  cases this with
  | clean ws hs hp hd => exact ⟨ws, hs, hp, hd⟩

/-- The mandatory checks at one state, one by one: the step does not fault, the generated
range checks (`type_checks`, slot 0 when the state type states a bound) hold or are absent,
every invariant request occurrence evaluates to `true`, and the state is not an enabled
deadlock. -/
structure Checks (ctx : Ctx) (v : Val) : Prop where
  stepClean : ∃ ws, step ctx v = .done ws false ∧ ¬ (ctx.frame.deadlock.enabled = true ∧ ws = [])
  typeChecks : generated ctx.frame v = .ok none ∨ generated ctx.frame v = .ok (some (.verdict .holds))
  invariants : ∀ r ∈ ctx.frame.requests,
    evalBlock budget ctx ⟨[], some v, []⟩ r.2.body = .ok (.bool true)

theorem predOf_holds {r : Res Val} (h : predOf r = .verdict .holds) : r = .ok (.bool true) := by
  unfold predOf at h
  split at h <;> first | rfl | cases h

theorem clean_checks {ctx : Ctx} {v : Val} (h : diagnose ctx v = .ok none) : Checks ctx v := by
  cases diagnose_explains h with
  | clean ws hs hp hd =>
    refine ⟨⟨ws, hs, hd⟩, ?_, fun r m => ?_⟩
    · have hg : ∀ p ∈ (match generated ctx.frame v with
          | .ok p => p.toList
          | .fault => [Pred.verdict .faults]
          | .gap g => [Pred.gap g]), p = .verdict .holds :=
        fun p m => hp p (List.mem_append_left _ m)
      cases e : generated ctx.frame v with
      | ok p =>
        cases p with
        | none => exact .inl rfl
        | some q =>
          rw [e] at hg
          exact .inr (by rw [hg q (by simp)])
      | fault => rw [e] at hg; exact absurd (hg (.verdict .faults) (by simp)) (by simp)
      | gap g => rw [e] at hg; exact absurd (hg (.gap g) (by simp)) (by simp)
    · exact predOf_holds (hp _ (List.mem_append_right _ (List.mem_map_of_mem m)))

/-- Closure proves the mandatory checks at every reachable state. -/
theorem closure_mandatory {ctx : Ctx} {starts S : List Val} (c : Closure ctx starts S)
    {v : Val} (r : Reachable ctx starts v) : Checks ctx v :=
  clean_checks (c.clean v (reachable_mem c.starts c.closed r))

/-- The source closure theorem: a checked certificate proves the model safe. -/
theorem closure_safe {g : Graph} {m : String} {S : List Val}
    (h : checkSafe g m S = true) : Safe g m := checkSafe_sound h

/-! ## Replay -/

/-- From a state, the rest of a reported trace: each state is clean and steps legally to
the next, and the last state has the reported first failure. -/
def Path (ctx : Ctx) (f : Failure) : Val → List Val → Prop
  | v, [] => diagnose ctx v = .ok (some f)
  | v, w :: ws => diagnose ctx v = .ok none ∧ Follows ctx v w ∧ Path ctx f w ws

/-- The source replay statement for a trace given start first, as the engine reports it:
a legal start, legal steps, a clean prefix, and the reported first failure at the end,
named by the slot's shared identity when it is a predicate slot. -/
def Replay (g : Graph) (m : String) (tr : List Val) (f : Failure) : Prop :=
  match load g m, tr with
  | .ready ctx starts, s :: rest => s ∈ starts ∧ Path ctx f s rest
  | _, _ => False

def pathB (ctx : Ctx) (f : Failure) : Val → List Val → Bool
  | v, [] => decide (diagnose ctx v = .ok (some f))
  | v, w :: ws => decide (diagnose ctx v = .ok none) && decide (w ∈ successors ctx v) &&
      pathB ctx f w ws

theorem pathB_sound {ctx : Ctx} {f : Failure} :
    ∀ {v : Val} {ws : List Val}, pathB ctx f v ws = true → Path ctx f v ws
  | _, [], h => by simpa [pathB, Path] using h
  | _, _ :: _, h => by
    simp only [pathB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, pathB_sound h.2⟩

def checkReplay (g : Graph) (m : String) (tr : List Val) (f : Failure) : Bool :=
  match load g m, tr with
  | .ready ctx starts, s :: rest => decide (s ∈ starts) && pathB ctx f s rest
  | _, _ => false

theorem checkReplay_sound {g : Graph} {m : String} {tr : List Val} {f : Failure}
    (h : checkReplay g m tr f = true) : Replay g m tr f := by
  unfold checkReplay at h
  unfold Replay
  split at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, pathB_sound h.2⟩
  · cases h

theorem path_trace {ctx : Ctx} {starts : List Val} {f : Failure} :
    ∀ {v : Val} {ws acc : List Val}, Path ctx f v ws → IsTrace ctx starts (v :: acc) →
      (∀ u ∈ acc, diagnose ctx u = .ok none) →
      ∃ w rest, (ws.reverse ++ v :: acc) = w :: rest ∧ IsTrace ctx starts (w :: rest) ∧
        (∀ u ∈ rest, diagnose ctx u = .ok none) ∧ diagnose ctx w = .ok (some f)
  | v, [], acc, p, t, c => ⟨v, acc, by simp, t, c, p⟩
  | v, w :: ws, acc, p, t, c => by
    obtain ⟨dv, fw, pw⟩ := p
    obtain ⟨x, rest, e, t', c', d⟩ := path_trace (acc := v :: acc) pw ⟨t, fw⟩
      (fun u m => by cases m with | head => exact dv | tail _ m => exact c u m)
    exact ⟨x, rest, by simpa using e, t', c', d⟩

/-- A replay is the #531 violation of the same trace, final state first. -/
theorem replay_violation {g : Graph} {m : String} {tr : List Val} {f : Failure}
    (h : Replay g m tr f) : Violation g m tr.reverse f := by
  unfold Replay at h
  unfold Violation
  split at h
  · rename_i ctx starts s rest e
    obtain ⟨x, xs, ex, t, c, d⟩ := path_trace (acc := []) h.2 h.1 (by simp)
    rw [e]
    simp only [List.reverse_cons]
    have : rest.reverse ++ [s] = x :: xs := by simpa using ex
    rw [this]
    exact ⟨t, c, d⟩
  · cases h

/-- The failure a replay ends in, explained by the fault priority. -/
theorem replay_explains {ctx : Ctx} {f : Failure} :
    ∀ {v : Val} {ws : List Val}, Path ctx f v ws →
      ∃ w, (v :: ws).getLast? = some w ∧ Diagnosis ctx w (some f)
  | v, [], p => ⟨v, rfl, diagnose_explains p⟩
  | _, w :: ws, ⟨_, _, p⟩ => by
    obtain ⟨x, e, d⟩ := replay_explains p
    exact ⟨x, by simpa [List.getLast?_cons_cons] using e, d⟩

/-- A replay's last state has the reported failure, for the reason its case names. -/
theorem replay_explained {g : Graph} {m : String} {tr : List Val} {f : Failure}
    (h : Replay g m tr f) :
    match load g m with
    | .ready ctx _ => ∃ w, tr.getLast? = some w ∧ Diagnosis ctx w (some f)
    | _ => False := by
  unfold Replay at h
  split at h
  · rename_i ctx starts s rest e
    rw [e]
    exact replay_explains h.2
  · cases h

/-- The slot a predicate failure names, by shared identity: `generated` for slot 0 when the
state type states a bound, otherwise the invariant request occurrence. -/
def Failure.slot? (fr : Frame) : Failure → Res (Option Scope.Slot)
  | .predicateFault i | .predicateFalse i => fr.slots.bind fun ss => .ok ss[i]?
  | _ => .ok none

def namesSlot (g : Graph) (m : String) (f : Failure) (s : Scope.Slot) : Bool :=
  match load g m with
  | .ready ctx _ => decide (f.slot? ctx.frame = .ok (some s))
  | _ => false

/-! ## Bounded keys of a passing generated check

The generated check reads a table keyed by a range at every key (`checkValue`, `Map`). These
lemmas carry that reading out of the check: at a state that passes the mandatory checks, such a
table holds only keys within its key type. -/

theorem mapM'_ok {α β} {f : α → Res β} :
    ∀ {xs : List α} {ys : List β}, mapM' f xs = .ok ys →
      ys.length = xs.length ∧ ∀ p ∈ xs.zip ys, f p.1 = .ok p.2
  | [], ys, h => by simp [mapM'] at h; subst h; simp
  | x :: xs, ys, h => by
    simp only [mapM'] at h
    cases hx : f x with
    | ok y =>
      cases hr : mapM' f xs with
      | ok zs =>
        simp [hx, hr, Bind.bind, Res.bind, Pure.pure] at h
        subst h
        have ih := mapM'_ok hr
        refine ⟨by simp [ih.1], ?_⟩
        intro p hp
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact hx
        · exact ih.2 p hp
      | fault => simp [hx, hr, Bind.bind, Res.bind] at h
      | gap g => simp [hx, hr, Bind.bind, Res.bind] at h
    | fault => simp [hx, Bind.bind, Res.bind] at h
    | gap g => simp [hx, Bind.bind, Res.bind] at h

theorem allOk_true {α} {f : α → Res Bool} :
    ∀ {xs : List α}, allOk f xs = .ok true → ∀ x ∈ xs, f x = .ok true
  | [], _, x, hx => by cases hx
  | y :: ys, h, x, hx => by
    simp only [allOk] at h
    cases hy : f y with
    | ok b =>
      cases b with
      | false => simp [hy, Bind.bind, Res.bind, Pure.pure] at h
      | true =>
        simp only [hy, Bind.bind, Res.bind, ite_true] at h
        cases hx with
        | head => exact hy
        | tail _ hm => exact allOk_true h x hm
    | fault => simp [hy, Bind.bind, Res.bind] at h
    | gap g => simp [hy, Bind.bind, Res.bind] at h

theorem checkValue_range_true {ctx : Ctx} {n : Nat} {a b : Int} {w : Val}
    (h : checkValue ctx .range n (.range a b) w = .ok true) : ∃ z, w = .int z ∧ a ≤ z ∧ z ≤ b := by
  cases n with
  | zero => simp [checkValue] at h
  | succ n =>
    cases w <;> simp [checkValue] at h
    exact ⟨_, rfl, h⟩

/-- A table whose key type is a range passes the range check only if every key is an integer
in the range. -/
theorem checkValue_map_keys {ctx : Ctx} {n : Nat} {a b : Int} {vt : VTy} {ks vs : Vals}
    (h : checkValue ctx .range (n + 1) (.map (.range a b) vt) (.map ks vs) = .ok true) :
    ∀ k ∈ ks.toList, ∃ z, k = .int z ∧ a ≤ z ∧ z ≤ b := by
  intro k hk
  simp only [checkValue] at h
  cases e : allOk (checkValue ctx .range n (.range a b)) ks.toList with
  | ok c =>
    cases c with
    | false => simp [e, Bind.bind, Res.bind, Pure.pure] at h
    | true => exact checkValue_range_true (allOk_true e k hk)
  | fault => simp [e, Bind.bind, Res.bind] at h
  | gap g => simp [e, Bind.bind, Res.bind] at h

/-- The `i`th pair of a zip is a member of it, read through the two lists' `i`th elements. -/
theorem zip_mem_at {α β} {xs : List α} {ys : List β} {i : Nat} (hx : i < xs.length) (hy : i < ys.length) :
    (xs[i], ys[i]) ∈ xs.zip ys := by
  have hz : i < (xs.zip ys).length := by simp; omega
  have e : (xs.zip ys)[i] = (xs[i], ys[i]) := List.getElem_zip
  rw [← e]
  exact List.getElem_mem hz

/-- **A passing generated check reads every bounded field.** When the generated check holds at
a state, every state field whose type states a bound holds a value within its type, as
`withinType` reads it. -/
theorem generated_within {fr : Frame} {v : Val} {d : FieldDecl} {w : Val}
    {nm : String} {ns : List String} {vs : Vals}
    (h : generated fr v = .ok (some (.verdict .holds)))
    (hd : d ∈ fr.state.fields) (hb : typeBound fr bodyDepth d.ty = .ok true)
    (hv : v = .record nm ns vs) (hw : field d.name.text ns vs.toList = some w) :
    withinType fr d.ty w = .ok true := by
  subst hv
  unfold generated at h
  cases hm : mapM' (fun (d : FieldDecl) => typeBound fr bodyDepth d.ty) fr.state.fields with
  | fault => simp [hm, Bind.bind, Res.bind] at h
  | gap g => simp [hm, Bind.bind, Res.bind] at h
  | ok marks =>
    have ⟨hlen, hall⟩ := mapM'_ok hm
    obtain ⟨i, hi, hdi⟩ := List.getElem_of_mem hd
    have hi' : i < marks.length := by omega
    have hmark : marks[i] = true := by
      have e := hall _ (zip_mem_at hi hi')
      simp only at e
      rw [hdi, hb] at e
      injection e with e
      exact e.symm
    simp only [hm, Bind.bind, Res.bind] at h
    split at h
    · cases h
    · split at h
      · next _ rows hr =>
        simp [Pure.pure] at h
        have ⟨rlen, rall⟩ := mapM'_ok hr
        have hz : i < (fr.state.fields.zip marks).length := by simp; omega
        have hri : i < rows.length := by omega
        have e := rall _ (zip_mem_at hz hri)
        rw [List.getElem_zip] at e
        simp only [hdi, hmark, hw, ite_true] at e
        rw [e]
        cases hx : rows[i]
        · exact absurd (hx ▸ List.getElem_mem hri) h
        · rfl
      · cases h
      · cases h

/-- **Keys of a passing generated check.** When the generated check holds at a state, a state
field whose declared type is a table keyed by a range holds only integer keys within the
range. -/
theorem generated_keys_in_range {fr : Frame} {v : Val} {d : FieldDecl}
    {nm : String} {ns : List String} {vs ks ws : Vals} {a b : Int} {vt : VTy}
    (h : generated fr v = .ok (some (.verdict .holds)))
    (hd : d ∈ fr.state.fields) (hb : typeBound fr bodyDepth d.ty = .ok true)
    (ht : ofType ⟨fr, []⟩ d.ty = some (.map (.range a b) vt))
    (hv : v = .record nm ns vs) (hw : field d.name.text ns vs.toList = some (.map ks ws)) :
    ∀ k ∈ ks.toList, ∃ z, k = .int z ∧ a ≤ z ∧ z ≤ b := by
  have e := generated_within h hd hb hv hw
  unfold withinType at e
  simp only [ht] at e
  exact checkValue_map_keys (n := 15) e

/-- A state field whose type states a bound makes the generated check present: it is never
absent at a state record. -/
theorem generated_present {fr : Frame} {v : Val} {d : FieldDecl}
    {nm : String} {ns : List String} {vs : Vals}
    (hd : d ∈ fr.state.fields) (hb : typeBound fr bodyDepth d.ty = .ok true)
    (hv : v = .record nm ns vs) : generated fr v ≠ .ok none := by
  subst hv
  intro h
  unfold generated at h
  cases hm : mapM' (fun (d : FieldDecl) => typeBound fr bodyDepth d.ty) fr.state.fields with
  | fault => simp [hm, Bind.bind, Res.bind] at h
  | gap g => simp [hm, Bind.bind, Res.bind] at h
  | ok marks =>
    have ⟨hlen, hall⟩ := mapM'_ok hm
    obtain ⟨i, hi, hdi⟩ := List.getElem_of_mem hd
    have hi' : i < marks.length := by omega
    have hmark : marks[i] = true := by
      have e := hall _ (zip_mem_at hi hi')
      simp only at e
      rw [hdi, hb] at e
      injection e with e
      exact e.symm
    have hany : marks.any id = true := List.any_eq_true.mpr ⟨marks[i], List.getElem_mem hi', by simp [hmark]⟩
    simp only [hm, Bind.bind, Res.bind, hany] at h
    split at h
    · next hc => simp at hc
    · generalize mapM' _ (fr.state.fields.zip marks) = r at h
      cases r <;> simp [Pure.pure] at h

/-- **Safe states keep their keys in range.** At a state that passes the mandatory checks, a
state field whose declared type is a table keyed by a range holds only integer keys within the
range. With `closure_mandatory`, this holds at every state of a checked closure. -/
theorem checks_keys_in_range {ctx : Ctx} {v : Val} {d : FieldDecl}
    {nm : String} {ns : List String} {vs ks ws : Vals} {a b : Int} {vt : VTy}
    (c : Checks ctx v)
    (hd : d ∈ ctx.frame.state.fields) (hb : typeBound ctx.frame bodyDepth d.ty = .ok true)
    (ht : ofType ⟨ctx.frame, []⟩ d.ty = some (.map (.range a b) vt))
    (hv : v = .record nm ns vs) (hw : field d.name.text ns vs.toList = some (.map ks ws)) :
    ∀ k ∈ ks.toList, ∃ z, k = .int z ∧ a ≤ z ∧ z ≤ b := by
  rcases c.typeChecks with h | h
  · exact absurd h (generated_present hd hb hv)
  · exact generated_keys_in_range h hd hb ht hv hw

end SourceSem
