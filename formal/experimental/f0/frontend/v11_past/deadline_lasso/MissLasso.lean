import V11PastCert
import V11FairRefineCert

/-!
# A candidate lasso for a supplied deadline miss

Only the route from the last supplied state is required. The budget counts
states in the finite representation, including the cycle and counting the
shared endpoint once. This does not bind a source occurrence or certify that
the supplied cut is the first crossing.
-/

namespace F0.V11.MissLasso

inductive Failure where
  | limit
  | history
  | missing
  | inconsistent
  | rejected

/-- A checked suffix follows precisely the entries selected by lookup.
For a step, 'leads' checks both the legal edge and the strict rank drop.
For a loop it checks the empty stem, matching head and fair closing cycle. -/
inductive Route (c : TemporalContext) (ways : Map Way) : V → Loop V → Prop where
  | loop {v l} (found : ways.find v = some (.loop l))
      (ok : leads c ways v (.loop l) = true) : Route c ways v l
  | step {v n w l} (found : ways.find v = some (.step n w))
      (ok : leads c ways v (.step n w) = true) (rest : Route c ways w l) :
      Route c ways v ⟨v :: l.stem, l.head, l.tail⟩

theorem Route.start {c ways v l} (route : Route c ways v l) : l.run 0 = v := by
  cases route with
  | loop _ ok =>
    simp only [leads, Bool.and_eq_true] at ok
    rw [Loop.run, List.isEmpty_iff.mp ok.1.1, ← same_iff.mp ok.1.2]
    simp [Loop.after]
  | step => rfl

/-- Fuel bounds the walk independently of the untrusted ranks. Check cycle
size before 'leads' enumerates edges. No global closure test is needed. -/
def follow (c : TemporalContext) (ways : Map Way) :
    Nat → (v : V) → Except Failure {l : Loop V // Route c ways v l}
  | 0, _ => .error .limit
  | fuel + 1, v =>
    match found : ways.find v with
    | none => .error .missing
    | some (.loop l) =>
      if l.tail.length > fuel then .error .limit
      else if ok : leads c ways v (.loop l) = true then .ok ⟨l, .loop found ok⟩
      else .error .inconsistent
    | some (.step n w) =>
      if ok : leads c ways v (.step n w) = true then
        match follow c ways fuel w with
        | .error e => .error e
        | .ok s => .ok ⟨⟨v :: s.val.stem, s.val.head, s.val.tail⟩, .step found ok s.property⟩
      else if (ways.find w).isNone then .error .missing
      else .error .inconsistent

/-- 'front' contains only positions strictly before the endpoint. -/
def attach (front : List V) (s : Loop V) : Loop V :=
  ⟨front ++ s.stem, s.head, s.tail⟩

theorem attach_before (s : Loop V) (front : List V) (i : Nat) (hi : i < front.length) :
    (attach front s).run i = front[i] := by
  induction front generalizing i with
  | nil => cases hi
  | cons a xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem attach_after (s : Loop V) (front : List V) (i : Nat) :
    (attach front s).run (front.length + i) = s.run i := by
  induction front with
  | nil => simp [attach, Loop.run]
  | cons a xs ih =>
    change (attach (a :: xs) s).run (xs.length.succ + i) = s.run i
    rw [Nat.succ_add]
    exact ih

def valid (c : PastContext) (j : JudgedP) (x : Miss) (l : Loop V) : Bool :=
  match j.form with
  | .always _ => false
  | .within .. =>
    c.older.fairly l && l.states.all c.older.fairness.answered &&
      goesOn c.base l && c.refutes j l x

/-- Check the offset before indexing or calling 'refutes', whose deadline
test constructs a range of length 'far'. The cycle shares the same cap. -/
def make (cap : Nat) (c : PastContext) (j : JudgedP) (x : Miss)
    (history : List V) (ways : Map Way) : Except Failure (Loop V) :=
  let n := x.at_ + x.far
  if n < cap then
    if history.length = n + 1 then
      match history[n]? with
      | none => .error .history
      | some v =>
        match follow c.older ways (cap - n) v with
        | .error e => .error e
        | .ok s =>
          let l := attach (history.take n) s.val
          if valid c j x l then .ok l else .error .rejected
    else .error .history
  else .error .limit

theorem valid_sound {c j x l} (ok : valid c j x l = true) :
    c.Refutes j l.run ∧ c.base.Progresses l.run ∧ c.older.fairness.Fair l.run ∧
    ∀ i, j.Answers (l.run i) ∧ c.older.fairness.Answers (l.run i) := by
  unfold valid at ok
  split at ok
  · cases ok
  · simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨fair, answers⟩, progress⟩, refutes⟩ := ok
    have failure := PastContext.refutes_sound refutes
    exact ⟨failure, goesOn_sound progress, (TemporalContext.fairly_sound fair).2,
      fun i => ⟨failure.answers i,
        Fairness.answered_iff.mp (List.all_eq_true.mp answers _ (l.run_mem i))⟩⟩

/-- The last history index is also suffix index zero. Earlier occurrences
of that value stay in the stem, even if they are adjacent. -/
theorem make_sound {cap c j x history ways l} (ok : make cap c j x history ways = .ok l) :
    history.length = x.at_ + x.far + 1 ∧
    (∀ i (hi : i < history.length), l.run i = history[i]) ∧
    (∃ v s, history[x.at_ + x.far]? = some v ∧ Route c.older ways v s ∧
      ∀ i, l.run (x.at_ + x.far + i) = s.run i) ∧
    c.Refutes j l.run ∧ c.base.Progresses l.run ∧ c.older.fairness.Fair l.run ∧
    ∀ i, j.Answers (l.run i) ∧ c.older.fairness.Answers (l.run i) := by
  simp only [make] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i len
  split at ok
  · cases ok
  rename_i v last
  split at ok
  · cases ok
  rename_i s _
  split at ok <;> try contradiction
  rename_i checked
  cases ok
  have size : (history.take (x.at_ + x.far)).length = x.at_ + x.far := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  have tail (i : Nat) :
      (attach (history.take (x.at_ + x.far)) s.val).run (x.at_ + x.far + i) = s.val.run i := by
    have eq := attach_after s.val (history.take (x.at_ + x.far)) i
    rw [size] at eq
    exact eq
  refine ⟨len, ?_, ⟨v, s.val, last, s.property, tail⟩, valid_sound checked⟩
  intro i hi
  by_cases early : i < x.at_ + x.far
  · exact (attach_before s.val (history.take (x.at_ + x.far)) i (by omega)).trans List.getElem_take
  · have eq : i = x.at_ + x.far := by omega
    subst i
    obtain ⟨_, atEnd⟩ := List.getElem?_eq_some_iff.mp last
    exact (tail 0).trans (s.property.start.trans atEnd.symm)

end F0.V11.MissLasso
