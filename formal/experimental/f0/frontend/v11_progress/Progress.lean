import SymEdge
import V11Temporal

/-!
# Progress under fairness, without listing a state

`V11Temporal` says what a fair behavior is. `V11TemporalCert` proves an eventuality from the product of all states
with the formula, so it needs the states. Here a rank over an invariant does the same for `eventually`. The invariant can be that
of `SymInduct`, and the fall of the rank a step property that `SymEdge` proves.

Three things are easy to get wrong, and each would prove a property that is false:

- every state may stutter, so the fall of the rank on the steps of `next` alone proves nothing. `Ranked` asks for a
  clause of the fairness, and `unfair_refutes` is the behavior that breaks the property without one;
- where the action of a clause faults or has a gap, it is neither disabled nor taken. No run that stays there is fair,
  and an eventuality would hold of none at all. So `Enabled` asks for a successor and not only for `¬ Disabled`;
- a fairness that no behavior keeps makes every property true. `continues` gives a fair behavior from every state of
  the invariant, which is what `TemporalContext.Holds` asks as `closed`.
-/

namespace F0.V11.Progress

/-- The action of the clause runs through at `v` and gives a state other than `v`. -/
def Enabled (f : Fairness) (k : Clause) (v : V) : Prop := ∃ w ws, f.changes k v = .ok (w :: ws)

theorem Enabled.not_disabled {f k v} (h : Enabled f k v) : ¬ f.Disabled k v := by
  obtain ⟨w, ws, e⟩ := h
  intro d
  unfold Fairness.Disabled at d
  rw [e] at d
  cases d

/-- A step that takes an action changes the state. -/
theorem changed {f : Fairness} {k v w} (h : f.Takes k v w) : w ≠ v := by
  obtain ⟨ws, e, m⟩ := h
  unfold Fairness.changes at e
  split at e <;> try contradiction
  cases e
  rintro rfl
  simp [same_iff.mpr rfl] at m

/-! ## The rule -/

/-- Within `I` and until `Q`, the clause `k` stays enabled, no step raises the rank, and a step that takes the action of
`k` lowers it. -/
structure Ranked (p : Program) (f : Fairness) (k : Clause) (I Q : V → Prop) (rank : V → Nat) : Prop where
  clause : k ∈ f.clauses
  enabled : ∀ v, I v → ¬ Q v → Enabled f k v
  kept : ∀ v, I v → ¬ Q v → ∀ w ∈ p.edges v, Q w ∨ (I w ∧ rank w ≤ rank v)
  falls : ∀ v, I v → ¬ Q v → ∀ w ∈ p.edges v, f.Takes k v w → Q w ∨ rank w < rank v

/-- **Progress.** A fair run that is in `I` at some place reaches `Q` from there on. The clause may be weak or strong. -/
theorem Ranked.eventually {p f k I Q rank} (r : Ranked p f k I Q rank) {σ : Nat → V} (runs : p.Runs σ)
    (fair : f.Fair σ) {n} (inside : I (σ n)) : ∃ m, n ≤ m ∧ Q (σ m) := by
  apply Classical.byContradiction
  intro none_
  have never : ∀ m, n ≤ m → ¬ Q (σ m) := fun m le q => none_ ⟨m, le, q⟩
  have one : ∀ m, n ≤ m → I (σ m) → I (σ (m + 1)) ∧ rank (σ (m + 1)) ≤ rank (σ m) := by
    intro m le i
    rcases runs m with same | edge
    · rw [same]; exact ⟨i, Nat.le_refl _⟩
    · exact (r.kept _ i (never m le) _ edge).resolve_left (never (m + 1) (by omega))
  have all : ∀ d, I (σ (n + d)) := by
    intro d
    induction d with
    | zero => exact inside
    | succ d ih => exact (one (n + d) (by omega) ih).1
  have inv : ∀ m, n ≤ m → I (σ m) := by
    intro m le
    have := all (m - n)
    rwa [show n + (m - n) = m by omega] at this
  have down : ∀ d m, n ≤ m → rank (σ (m + d)) ≤ rank (σ m) := by
    intro d m le
    induction d with
    | zero => exact Nat.le_refl _
    | succ d ih => exact Nat.le_trans (one (m + d) (by omega) (inv _ (by omega))).2 ih
  have often : ∀ i, ∃ m, i ≤ m ∧ f.Takes k (σ m) (σ (m + 1)) := by
    rcases fair k r.clause with off | on
    · exfalso
      have on := fun m le => (r.enabled _ (inv m le) (never m le)).not_disabled
      split at off
      · obtain ⟨m, le, d⟩ := off n
        exact on m le d
      · obtain ⟨i, d⟩ := off
        exact on (max n i) (by omega) (d _ (by omega))
    · exact on
  have empty : ∀ b m, n ≤ m → rank (σ m) < b → False := by
    intro b
    induction b with
    | zero => intro m _ lt; omega
    | succ b ih =>
      intro m le lt
      obtain ⟨j, after, takes⟩ := often m
      have low := down (j - m) m le
      rw [show m + (j - m) = j by omega] at low
      have edge := (runs j).resolve_left (changed takes)
      have fall := (r.falls _ (inv j (by omega)) (never j (by omega)) _ edge takes).resolve_left
        (never (j + 1) (by omega))
      exact ih (j + 1) (by omega) (by omega)
  exact empty _ n (Nat.le_refl _) (Nat.lt_succ_self _)

/-- The usual way to get there: every step that changes the state lowers the rank, whatever action made it. -/
theorem Ranked.of_changes {p f k I Q rank} (clause : k ∈ f.clauses) (enabled : ∀ v, I v → ¬ Q v → Enabled f k v)
    (closed : ∀ v, I v → ∀ w ∈ p.edges v, I w)
    (falls : ∀ v, I v → ∀ w ∈ p.edges v, w = v ∨ rank w < rank v) : Ranked p f k I Q rank where
  clause := clause
  enabled := enabled
  kept v i _ w m := .inr ⟨closed v i w m, (falls v i w m).elim (fun e => e ▸ Nat.le_refl _) Nat.le_of_lt⟩
  falls v i _ w m t := .inr ((falls v i w m).resolve_left (changed t))

/-! ## A fair behavior exists -/

/-- What `TemporalContext.Continues` says, of a program and a fairness. -/
def Continues (p : Program) (f : Fairness) (v : V) : Prop := ∃ σ, σ 0 = v ∧ p.Runs σ ∧ f.Fair σ

theorem continues_iff {c : TemporalContext} {v} : c.Continues v ↔ Continues c.base c.fairness v := .rfl

/-- Until `Q` some step goes on and lowers the rank, and at `Q` no clause asks for a step. -/
theorem continues {p : Program} {f : Fairness} {I Q : V → Prop} {rank : V → Nat}
    (moves : ∀ v, I v → ¬ Q v → ∃ w ∈ p.edges v, I w ∧ rank w < rank v)
    (rests : ∀ v, I v → Q v → ∀ k ∈ f.clauses, f.Disabled k v) {v} (inside : I v) : Continues p f v := by
  have run : ∀ b v, I v → rank v < b → ∃ σ : Nat → V, σ 0 = v ∧ p.Runs σ ∧
      ∃ n, ∀ m, n ≤ m → ∀ k ∈ f.clauses, f.Disabled k (σ m) := by
    intro b
    induction b with
    | zero => intro v _ lt; omega
    | succ b ih =>
      intro v i lt
      by_cases q : Q v
      · exact ⟨fun _ => v, rfl, fun _ => .inl rfl, 0, fun _ _ => rests v i q⟩
      · obtain ⟨w, m, j, low⟩ := moves v i q
        obtain ⟨σ, first, runs, n, off⟩ := ih w j (by omega)
        refine ⟨fun | 0 => v | n + 1 => σ n, rfl, ?_, n + 1, ?_⟩
        · intro i
          cases i with
          | zero => exact .inr (show σ 0 ∈ p.edges v from first.symm ▸ m)
          | succ i => exact runs i
        intro m le
        cases m with
        | zero => omega
        | succ m => exact off m (by omega)
  obtain ⟨σ, first, runs, n, off⟩ := run _ v inside (Nat.lt_succ_self _)
  refine ⟨σ, first, runs, fun k m => .inl ?_⟩
  split
  · exact fun i => ⟨max n i, by omega, off _ (by omega) k m⟩
  · exact ⟨n, fun i le => off i le k m⟩

/-! ## What the rule cannot prove -/

/-- **Without fairness** a start stutters forever, and what is not true there never comes true. -/
theorem unfair_refutes {p : Program} {f : Fairness} {Q : V → Prop} {v} (none_ : f.clauses = [])
    (start : v ∈ p.starts) (no : ¬ Q v) : ∃ σ, p.Behaves σ ∧ f.Fair σ ∧ ∀ n, ¬ Q (σ n) :=
  ⟨fun _ => v, ⟨start, fun _ => .inl rfl⟩, by simp [Fairness.Fair, none_], fun _ => no⟩

/-- The same if the only clauses are about actions that are disabled where the behavior stutters. -/
theorem idle_refutes {p : Program} {f : Fairness} {Q : V → Prop} {v} (off : ∀ k ∈ f.clauses, f.Disabled k v)
    (start : v ∈ p.starts) (no : ¬ Q v) : ∃ σ, p.Behaves σ ∧ f.Fair σ ∧ ∀ n, ¬ Q (σ n) := by
  refine ⟨fun _ => v, ⟨start, fun _ => .inl rfl⟩, fun k m => .inl ?_, fun _ => no⟩
  split
  · exact fun n => ⟨n, Nat.le_refl _, off k m⟩
  · exact ⟨0, fun _ _ => off k m⟩

/-- A fair behavior that never reaches `Q` leaves nothing to find: whatever clause, invariant and rank are tried, they
are no proof. -/
theorem refused {p : Program} {f : Fairness} {Q : V → Prop} (h : ∃ σ, p.Behaves σ ∧ f.Fair σ ∧ ∀ n, ¬ Q (σ n)) :
    ¬ ∃ k I rank, (∀ v ∈ p.starts, I v) ∧ Ranked p f k I Q rank := by
  rintro ⟨k, I, rank, starts, r⟩
  obtain ⟨σ, ⟨start, runs⟩, fair, never⟩ := h
  obtain ⟨m, _, q⟩ := r.eventually runs fair (starts _ start)
  exact never m q

/-- Why `Enabled` is not `¬ Disabled`: a clause whose action faults everywhere is never disabled, and no behavior is
fair. A rule that asked for less would prove every eventuality of such a model. -/
theorem faulty_vacuous {f : Fairness} {k} (clause : k ∈ f.clauses) (faults : ∀ v, f.changes k v = .fault) :
    (∀ v, ¬ f.Disabled k v) ∧ ∀ σ, ¬ f.Fair σ := by
  have on : ∀ v, ¬ f.Disabled k v := by
    intro v d
    unfold Fairness.Disabled at d
    rw [faults] at d
    cases d
  refine ⟨on, fun σ fair => ?_⟩
  rcases fair k clause with off | takes
  · split at off
    · obtain ⟨m, _, d⟩ := off 0
      exact on _ d
    · obtain ⟨n, d⟩ := off
      exact on _ (d n (Nat.le_refl _))
  · obtain ⟨m, _, ws, e, _⟩ := takes 0
    rw [faults] at e
    cases e

/-! ## From the constraints and the symbolic induction -/

/-- Without constraints the states within them are the reached ones. -/
theorem within_reached {c : Context} (free : c.constraints = []) {v} (h : Reached c.base v) : c.Within v := by
  have lets : ∀ {o w}, c.lets o w = .ok true := by
    obtain ⟨p, ks⟩ := c
    cases free
    intro o w
    cases o <;> rfl
  induction h with
  | start m => exact .start m lets
  | step _ m ih => exact .step ih m lets

theorem behaves_reached {p : Program} {σ : Nat → V} (h : p.Behaves σ) : ∀ n, Reached p (σ n)
  | 0 => .start h.1
  | n + 1 => by
    have before := behaves_reached h n
    rcases h.2 n with same | edge
    · rw [same]; exact before
    · exact .step before edge

theorem scan_none {p : Program} {e : Edge} : ∀ {ks : List StepProperty}, p.scan e ks = .ok none →
    ∀ k ∈ ks, p.holds k.pred [e.source, e.target] = .ok true
  | [], _, _, m => by cases m
  | k :: ks, h, j, m => by
    unfold Program.scan at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i one
        rcases List.mem_cons.mp m with rfl | m
        · exact one
        · exact scan_none h j m
      · cases h
      · cases h

/-- What an accepted step says of the properties: nothing changed, or each of them holds of the two states. -/
theorem judged_step {s : StepContext} {v w} (h : s.judge ⟨v, w⟩ = .ok none) :
    w = v ∨ ∀ k ∈ s.properties, s.table.holds k.pred [v, w] = .ok true := by
  unfold StepContext.judge at h
  split at h
  · rename_i same
    exact .inl (same_iff.mp same).symm
  · exact .inr (scan_none h)

/-- One path through `init` ends in `v`. No start is listed. -/
def startsAt (p : Prog) (i : Nat) (pick : List Sym.Pick) (v : V) : Bool :=
  match Sym.follow p Sym.nothing.cube Sym.deep [] budget [] (.call i []) pick with
  | some s => match s.known Sym.nothing.cube with
    | some u => u.same v
    | none => false
  | none => false

/-- Such a state is a start of the model. A control needs one by name. -/
theorem start_of {c : Context} {i pick v raw} (path : startsAt c.base.prog i pick v = true)
    (ran : Loads.initial c.base.prog i = .done raw false) : v ∈ (Loads.startAt c raw).base.starts := by
  unfold startsAt at path
  split at path <;> try contradiction
  rename_i s f
  split at path <;> try contradiction
  rename_i u k
  have sat : Sym.nothing.cube.Sat fun _ => .bool false :=
    (Sym.nothing_valid (T := fun _ => c.base.prog)).sat
  obtain ⟨w, m, e⟩ := Sym.follow_sound (p := c.base.prog) sat f raw false ran
  have e : w = u := Eq.trans e (Sym.known_sound sat k)
  rw [e, same_iff.mp path] at m
  exact mem_compact.mpr m

/-! ## What a property asks of all fair behaviors -/

/-- `TemporalContext.Holds`, of a program, a fairness and a property that nothing binds together. The proof that they
are those of a source is left to whoever uses this. -/
structure Holds (p : Program) (f : Fairness) (j : JudgedT) : Prop where
  atoms : ∀ v, Reached p v → ∀ i ∈ j.form.atoms, ∃ b, j.truth i v = .ok b
  actions : ∀ v, Reached p v → ∀ k ∈ f.clauses, ∃ ws, f.changes k v = .ok ws
  closed : ∀ v, Reached p v → Continues p f v
  sat : ∀ σ, p.Behaves σ → f.Fair σ → j.Sat σ

/-- It is the same thing for a `TemporalContext`, so nothing is weaker here. -/
theorem holds_iff {c : TemporalContext} {j} : c.Holds j ↔ Holds c.base c.fairness j :=
  ⟨fun h => ⟨fun v r => (h.answers v r).atoms, fun v r => (h.answers v r).actions, h.closed, h.sat⟩,
   fun h => ⟨fun v r => ⟨h.atoms v r, h.actions v r⟩, h.closed, h.sat⟩⟩

end F0.V11.Progress
