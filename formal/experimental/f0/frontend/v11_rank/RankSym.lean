import SymEdge
import V11Ranking

/-!
# A ranking by a symbolic invariant

`F0.V11.Ranked.Owes` asks eight things of every state within the constraints. `rankCheck` shows them from an
arbitrary state of the invariant that `Sym.covers` proves inductive, and lists no state:

- `rest` looks at the state alone: both predicates answer, and where the property waits the rank is no less than 0
  and a path of the helper leads to another state;
- `near` follows `next` with its source: a step stays in the region or reaches the goal, and does not raise the
  rank;
- `help` follows the helper with its source: the constraints admit each step, and it lowers the rank or leaves
  the region;
- `offers` reads off the program that `next` calls the helper on the same state, so that each of its steps is one
  of `next`.

The predicates and the rank run on the table that the loader links for the ranking, in the place where
`SymEdge` has the step properties. The helper runs on the model's own table.

Two shapes have no certificate here, though they may hold: a helper with a step that the constraints exclude, and
a `next` that does not call the helper.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)
open F0.Canonical (Coverage)

/-! ## What is asked, as expressions

The state is variable 0 and the state after a step is variable 1. -/

section
variable (r : Ranked)

def fromAt (i : Nat) : Core := .call r.from_ [.var i]
def toAt (i : Nat) : Core := .call r.to_ [.var i]
def rankOf (i : Nat) : Core := .call r.rank [.var i]
def fine : Core := .lit (.bool true)

/-- Both predicates answer, and the rank is no less than 0 where the property waits. -/
def restCore : Core :=
  .ite (fromAt r 0) (.ite (toAt r 0) fine (.op (.rel .le) [.lit (.int 0), rankOf r 0])) (.ite (toAt r 0) fine fine)

/-- The property does not wait. -/
def idleCore : Core := .ite (fromAt r 0) (toAt r 0) fine

/-- A step from the region stays there or reaches the goal, with no greater rank. -/
def nearCore : Core :=
  .ite (fromAt r 0)
    (.ite (toAt r 0) (.ite (fromAt r 1) fine (toAt r 1))
      (.ite (fromAt r 1) (.ite (toAt r 1) fine (.op (.rel .le) [rankOf r 1, rankOf r 0])) (toAt r 1)))
    fine

/-- If the property waits before and after the step, the rank is lower. -/
def downCore : Core :=
  .ite (fromAt r 0)
    (.ite (toAt r 0) fine
      (.ite (fromAt r 1) (.ite (toAt r 1) fine (.op (.rel .lt) [rankOf r 1, rankOf r 0])) fine))
    fine
end

theorem ite_yes {p : Prog} {n env c a b} (h : eval p (n + 1) env (.ite c a b) = .ok (.bool true)) :
    (eval p n env c = .ok (.bool true) ∧ eval p n env a = .ok (.bool true)) ∨
      (eval p n env c = .ok (.bool false) ∧ eval p n env b = .ok (.bool true)) := by
  change onBool (eval p n env c) (fun _ => eval p n env a) (fun _ => eval p n env b) _ _ = _ at h
  unfold onBool at h
  split at h <;> first | contradiction | (rename_i e; first | exact .inl ⟨e, h⟩ | exact .inr ⟨e, h⟩)

theorem ints_of {o : Rel} {p : Prog} {n env a b} (h : eval p (n + 1) env (.op (.rel o) [a, b]) = .ok (.bool true)) :
    ∃ x y, eval p n env a = .ok (.int x) ∧ eval p n env b = .ok (.int y) ∧
      apply (.rel o) [.int x, .int y] = .ok (.bool true) := by
  change (evals (eval p n env) [a, b]).bind (apply (.rel o)) = _ at h
  simp only [evals] at h
  cases ea : eval p n env a with
  | ok x =>
    cases eb : eval p n env b with
    | ok y =>
      simp only [ea, eb, Res.bind] at h
      have both : ∃ i j, x = .int i ∧ y = .int j := by
        cases x <;> cases y <;> first | exact ⟨_, _, rfl, rfl⟩ | (cases o <;> cases h)
      obtain ⟨i, j, rfl, rfl⟩ := both
      exact ⟨i, j, rfl, rfl, h⟩
    | _ => simp [ea, eb, Res.bind] at h
  | _ => simp [ea, Res.bind] at h

theorem var_at {p : Prog} {n env i v} (at_ : nth env i = some v) : eval p (n + 1) env (.var i) = .ok v := by
  change (match nth env i with | some v => Res.ok v | none => _) = _
  rw [at_]

theorem lit_at {p : Prog} {n env v} : eval p (n + 1) env (.lit v) = .ok v := rfl

/-- A call on a variable is the call on its value, at any fuel. -/
theorem call_at {p : Prog} {n f env i v x} (le : n ≤ budget) (at_ : nth env i = some v)
    (h : eval p n env (.call f [.var i]) = .ok x) : eval p budget [] (.call f [.lit v]) = .ok x := by
  have up := eval_mono le h (by intro _ e; cases e)
  refine Eq.trans ?_ up
  rw [show budget = budget - 2 + 2 from rfl]
  change evCall p (eval p (budget - 2 + 1)) [] f [.lit v] = evCall p (eval p (budget - 2 + 1)) env f [.var i]
  unfold evCall
  simp only [evals, var_at at_, lit_at]

section
variable {r : Ranked} {n : Nat} {env : List V} {i : Nat} {v : V}

theorem says_from {b} (le : n ≤ budget) (at_ : nth env i = some v)
    (h : eval r.table n env (fromAt r i) = .ok (.bool b)) : r.says r.from_ v = .ok b := by
  simp only [Ranked.says, call_at le at_ h]

theorem says_to {b} (le : n ≤ budget) (at_ : nth env i = some v)
    (h : eval r.table n env (toAt r i) = .ok (.bool b)) : r.says r.to_ v = .ok b := by
  simp only [Ranked.says, call_at le at_ h]

theorem rank_at {z} (le : n ≤ budget) (at_ : nth env i = some v)
    (h : eval r.table n env (rankOf r i) = .ok (.int z)) : r.rankAt v = .ok z := by
  simp only [Ranked.rankAt, call_at le at_ h]
end

theorem rest_means {r : Ranked} {v} (h : eval r.table budget [v] (restCore r) = .ok (.bool true)) :
    (∃ p q, r.says r.from_ v = .ok p ∧ r.says r.to_ v = .ok q) ∧
      (r.Waits v → ∃ z, r.rankAt v = .ok z ∧ 0 ≤ z) := by
  rcases ite_yes (n := budget - 1) h with ⟨p, h⟩ | ⟨p, h⟩ <;> rcases ite_yes (n := budget - 2) h with ⟨q, h⟩ | ⟨q, h⟩
  all_goals
    have p' := says_from (by decide) rfl p
    have q' := says_to (by decide) rfl q
    refine ⟨⟨_, _, p', q'⟩, fun w => ?_⟩
  · cases q'.symm.trans w.2
  · obtain ⟨x, y, ex, ey, le⟩ := ints_of (n := budget - 3) h
    cases ex
    exact ⟨y, rank_at (by decide) rfl ey, ile_iff.mp (V.bool.inj (Res.ok.inj le))⟩
  · cases p'.symm.trans w.1
  · cases p'.symm.trans w.1

theorem idle_means {r : Ranked} {v} (h : eval r.table budget [v] (idleCore r) = .ok (.bool true)) : ¬ r.Waits v := by
  rintro ⟨p, q⟩
  rcases ite_yes (n := budget - 1) h with ⟨_, h⟩ | ⟨h, _⟩
  · cases q.symm.trans (says_to (by decide) rfl h)
  · cases p.symm.trans (says_from (by decide) rfl h)

/-- What `Ranked.Owes.stay` and `edge` ask of any step. -/
def Near (r : Ranked) (v w : V) : Prop :=
  (r.says r.from_ v = .ok true → r.says r.from_ w = .ok true ∨ r.says r.to_ w = .ok true) ∧
    (r.Waits v → r.Waits w → ∃ x y, r.rankAt v = .ok x ∧ r.rankAt w = .ok y ∧ y ≤ x)

/-- What `edge` asks of a step of the helper. -/
def Down (r : Ranked) (v w : V) : Prop :=
  r.Waits v → r.Waits w → ∃ x y, r.rankAt v = .ok x ∧ r.rankAt w = .ok y ∧ y < x

theorem near_means {r : Ranked} {v w} (h : eval r.table budget [v, w] (nearCore r) = .ok (.bool true)) :
    Near r v w := by
  rcases ite_yes (n := budget - 1) h with ⟨p, h⟩ | ⟨p, _⟩
  · rcases ite_yes (n := budget - 2) h with ⟨q, h⟩ | ⟨q, h⟩
    · refine ⟨fun _ => ?_, fun k => ?_⟩
      · rcases ite_yes (n := budget - 3) h with ⟨p, _⟩ | ⟨_, q⟩
        · exact .inl (says_from (by decide) rfl p)
        · exact .inr (says_to (by decide) rfl q)
      · cases k.2.symm.trans (says_to (by decide) rfl q)
    · rcases ite_yes (n := budget - 3) h with ⟨p', h⟩ | ⟨p', q'⟩
      · refine ⟨fun _ => .inl (says_from (by decide) rfl p'), fun _ k => ?_⟩
        rcases ite_yes (n := budget - 4) h with ⟨q', _⟩ | ⟨_, h⟩
        · cases k.2.symm.trans (says_to (by decide) rfl q')
        · obtain ⟨y, x, ey, ex, le⟩ := ints_of (n := budget - 5) h
          exact ⟨x, y, rank_at (by decide) rfl ex, rank_at (by decide) rfl ey,
            ile_iff.mp (V.bool.inj (Res.ok.inj le))⟩
      · exact ⟨fun _ => .inr (says_to (by decide) rfl q'), fun _ k => by
          cases k.1.symm.trans (says_from (by decide) rfl p')⟩
  · have no := says_from (by decide) rfl p
    exact ⟨fun k => (by cases k.symm.trans no), fun k => (by cases k.1.symm.trans no)⟩

theorem down_means {r : Ranked} {v w} (h : eval r.table budget [v, w] (downCore r) = .ok (.bool true)) :
    Down r v w := by
  intro k k'
  rcases ite_yes (n := budget - 1) h with ⟨_, h⟩ | ⟨p, _⟩
  · rcases ite_yes (n := budget - 2) h with ⟨q, _⟩ | ⟨_, h⟩
    · cases k.2.symm.trans (says_to (by decide) rfl q)
    · rcases ite_yes (n := budget - 3) h with ⟨_, h⟩ | ⟨p, _⟩
      · rcases ite_yes (n := budget - 4) h with ⟨q, _⟩ | ⟨_, h⟩
        · cases k'.2.symm.trans (says_to (by decide) rfl q)
        · obtain ⟨y, x, ey, ex, lt⟩ := ints_of (n := budget - 5) h
          exact ⟨x, y, rank_at (by decide) rfl ex, rank_at (by decide) rfl ey,
            ilt_iff.mp (V.bool.inj (Res.ok.inj lt))⟩
      · cases k'.1.symm.trans (says_from (by decide) rfl p)
  · cases k.1.symm.trans (says_from (by decide) rfl p)

/-! ## Certificates -/

/-- Why a state is in order by itself. The first proof is of `restCore`. -/
inductive Rest where
  /-- The property does not wait here. -/
  | idle (rest idle : Total)
  /-- The path is one of the helper. The last proof is that the step at its end lowers the rank or leaves the
  region, so it changes the state. -/
  | goes (rest : Total) (path : List Pick) (down : Total)

/-- Why a step is in order. -/
inductive Close where
  | same
  | kept (t : Total)
  /-- A state constraint excludes the target: those before it hold, and it is false. -/
  | drop (before : List Total) (last : Total)
  /-- A step constraint excludes the step, and the state constraints hold. -/
  | bar (limits : List Total) (before : List Total) (last : Total)

/-- Why a step of the helper is in order. -/
inductive Lower where
  | same
  /-- The state constraints and the step constraints admit it, and the rank falls. -/
  | falls (limits steps : List Total) (down : Total)

section
variable (T : Tables) (c : Context) (r : Ranked)

def asks (x : Ctx) (env : List Sv) (e : Core) (t : Total) : Bool := t.check T .steps deep (some true) x budget env e

def limitIs (x : Ctx) (s : Sv) (b : Bool) (k : Constraint) (t : Total) : Bool :=
  t.check T .model deep (some b) x budget [s] (.call k.pred [.var 0])

/-- The state constraints before the first false one hold, and that one is false. -/
def cut (x : Ctx) (s : Sv) (last : Total) : List Constraint → List Total → Bool
  | k :: ks, t :: ts => limitIs T x s true k t && cut x s last ks ts
  | k :: _, [] => limitIs T x s false k last
  | [], _ => false

def rests (s : Sv) (x : Ctx) : Rest → Bool
  | .idle t u => asks T x [s] (restCore r) t && asks T x [s] (idleCore r) u
  | .goes t ps u => asks T x [s] (restCore r) t &&
      match follow c.base.prog x.cube deep [] budget [s] (.call r.helper [.var 0]) ps with
      | some w => asks T x [s, w] (downCore r) u
      | none => false

def closes (a s : Sv) (x : Ctx) : Close → Bool
  | .same => x.cube.equal a s
  | .kept t => asks T x [a, s] (nearCore r) t
  | .drop before last => cut T x s last c.filters before
  | .bar ls before last => zipAll (limitIs T x s true) c.filters ls && barred T x a s last c.steps before

def lowers (a s : Sv) (x : Ctx) : Lower → Bool
  | .same => x.cube.equal a s
  | .falls ls ts t => zipAll (limitIs T x s true) c.filters ls &&
      (zipAll (stepIs T x a s true) c.steps ts && asks T x [a, s] (downCore r) t)

def restGoal (x : Ctx) (s : Sv) (t : Case Rest) : Bool := Case.check T (rests T c r s) deep x t

/-- The same of the two parts of a pair. -/
def pairGoal {α} (f : Sv → Sv → Ctx → α → Bool) (x : Ctx) (p : Sv) (t : Case α) : Bool :=
  match p.fields x.cube with
  | some (_, [a, s]) => Case.check T (f a s) deep x t
  | _ => false
end

section
variable {T : Tables} {c : Context} {r : Ranked}

theorem asks_sound {x env e t ρ} (linked : T .steps = r.table) (v : x.Valid T ρ) (h : asks T x env e t = true) :
    eval r.table budget (env.map (Sv.inst ρ)) e = .ok (.bool true) := by
  obtain ⟨b, k, w⟩ := total_sound h ρ v
  cases beqBool_iff.mp w
  exact linked ▸ k

theorem limitIs_sound {x s b k t ρ} (same : T .model = c.base.prog) (v : x.Valid T ρ)
    (h : limitIs T x s b k t = true) : c.base.holds k.pred [s.inst ρ] = .ok b := by
  obtain ⟨d, e, w⟩ := total_sound h ρ v
  cases beqBool_iff.mp w
  rw [same] at e
  have := call_at (i := 0) (Nat.le_refl _) rfl e
  simp only [Program.holds, List.map_cons, List.map_nil, this]

theorem limits_sound {x s ls ρ} (same : T .model = c.base.prog) (v : x.Valid T ρ)
    (h : zipAll (limitIs T x s true) c.filters ls = true) : c.base.admits c.filters (s.inst ρ) = .ok true :=
  meets_true fun k m => (zipAll_mem h k m).elim fun _ h => limitIs_sound same v h

theorem cut_sound {x s last ρ} (same : T .model = c.base.prog) (v : x.Valid T ρ) :
    ∀ {ks ts}, cut T x s last ks ts = true → c.base.admits ks (s.inst ρ) = .ok false
  | [], _, h => by cases h
  | k :: ks, [], h => by simp only [Program.admits, Program.meets, limitIs_sound same v h]
  | k :: ks, t :: ts, h => by
    simp only [cut, Bool.and_eq_true] at h
    simp only [Program.admits, Program.meets, limitIs_sound same v h.1]
    exact cut_sound same v h.2

/-- What `rest` shows of a state. -/
structure Rested (c : Context) (r : Ranked) (v : V) : Prop where
  answers : ∃ p q, r.says r.from_ v = .ok p ∧ r.says r.to_ v = .ok q
  natural : r.Waits v → ∃ z, r.rankAt v = .ok z ∧ 0 ≤ z
  moves : r.Waits v → Gives (run c.base.prog budget [v] (.call r.helper [.var 0])) (v ≠ ·)

theorem restGoal_sound (linked : T .steps = r.table) : GoalSound T (restGoal T c r) (Rested c r) := by
  intro x s t ρ v h
  refine case_sound (fun y k v ok => ?_) v h
  cases k with
  | idle t u =>
    simp only [rests, Bool.and_eq_true] at ok
    have rest := rest_means (asks_sound (env := [s]) linked v ok.1)
    exact ⟨rest.1, rest.2, fun w => absurd w (idle_means (asks_sound (env := [s]) linked v ok.2))⟩
  | goes t ps u =>
    simp only [rests, Bool.and_eq_true] at ok
    have rest := rest_means (asks_sound (env := [s]) linked v ok.1)
    refine ⟨rest.1, rest.2, fun waits ws f ran => ?_⟩
    have ok := ok.2
    split at ok
    · rename_i w path
      obtain ⟨u', m, e⟩ := follow_sound (p := c.base.prog) (env := [s]) v.sat path ws f ran
      refine ⟨u', m, fun same => ?_⟩
      have down := down_means (asks_sound (env := [s, w]) linked v ok)
      rw [show Sv.inst ρ w = s.inst ρ from (show u' = w.inst ρ from e).symm.trans same.symm] at down
      obtain ⟨a, b, ea, eb, lt⟩ := down waits waits
      cases ea.symm.trans eb
      exact absurd lt (Int.lt_irrefl _)
    · cases ok

def Closes (c : Context) (r : Ranked) (v w : V) : Prop := v = w ∨ c.lets (some v) w = .ok false ∨ Near r v w

def Lowers (c : Context) (r : Ranked) (v w : V) : Prop := v = w ∨ (c.lets (some v) w = .ok true ∧ Down r v w)

theorem pairGoal_sound {α} {f : Sv → Sv → Ctx → α → Bool} {P : V → V → Prop}
    (each : ∀ {a s x k ρ}, x.Valid T ρ → f a s x k = true → P (a.inst ρ) (s.inst ρ)) :
    GoalSound T (pairGoal T f) fun p => ∃ i v w, p = .con i [v, w] ∧ P v w := by
  intro x p t ρ v ok
  unfold pairGoal at ok
  split at ok
  · rename_i i a s e
    exact ⟨i, _, _, fields_sound v.sat e, case_sound (fun _ _ v ok => each v ok) v ok⟩
  · cases ok

theorem closes_sound (same : T .model = c.base.prog) (linked : T .steps = r.table) {a s x k ρ} (v : x.Valid T ρ)
    (ok : closes T c r a s x k = true) : Closes c r (a.inst ρ) (s.inst ρ) := by
  cases k with
  | same => exact .inl (equal_sound v.sat ok)
  | kept t => exact .inr (.inr (near_means (asks_sound (env := [a, s]) linked v ok)))
  | drop before last =>
    refine .inr (.inl ?_)
    simp only [Context.lets, cut_sound same v ok]
  | bar ls before last =>
    simp only [closes, Bool.and_eq_true] at ok
    exact .inr (.inl (lets_from (limits_sound same v ok.1) (barred_sound same v ok.2)))

theorem lowers_sound (same : T .model = c.base.prog) (linked : T .steps = r.table) {a s x k ρ} (v : x.Valid T ρ)
    (ok : lowers T c r a s x k = true) : Lowers c r (a.inst ρ) (s.inst ρ) := by
  cases k with
  | same => exact .inl (equal_sound v.sat ok)
  | falls ls ts t =>
    simp only [lowers, Bool.and_eq_true] at ok
    refine .inr ⟨lets_from (limits_sound same v ok.1) (meets_true fun k m => ?_),
      down_means (asks_sound (env := [a, s]) linked v ok.2.2)⟩
    obtain ⟨t, h⟩ := zipAll_mem ok.2.1 k m
    exact stepIs_sound same v h
end

/-! ## The helper is a part of the step -/

/-- The action, on the state in variable `i`, has a branch that is a call of `f` on the same state. It looks through
choices, bindings and calls that pass the state on. -/
def offers (p : Prog) (f : Nat) : Nat → Nat → Act → Bool
  | 0, _, _ => false
  | k + 1, i, a => match a with
    | .arms as => as.any (offers p f k i)
    | .let_ _ a => offers p f k (i + 1) a
    | .call g [.var j] => Nat.beq i j && (Nat.beq g f || match nth p.acts g with
        | some b => offers p f k 0 b
        | none => false)
    | _ => false

/-- The whole run contains that of the helper on `v`, and the helper does not fault. -/
def Contains (p : Prog) (f : Nat) (v : V) (ws : List V) : Prop :=
  ∃ us, run p budget [v] (.call f [.var 0]) = .done us false ∧ ∀ u ∈ us, u ∈ ws

theorem runs_part {α} {f : α → Run} {a} : ∀ {as ws}, a ∈ as → runs f as = .done ws false →
    ∃ us, f a = .done us false ∧ ∀ u ∈ us, u ∈ ws
  | b :: as, ws, m, h => by
    change (f b).join (runs f as) = _ at h
    cases eb : f b with
    | gap => rw [eb] at h; cases runs f as <;> cases h
    | done us g =>
      cases er : runs f as with
      | gap => rw [eb, er] at h; cases h
      | done vs g' =>
        rw [eb, er] at h
        simp only [Run.join, Run.done.injEq, Bool.or_eq_false_iff] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨us, eb, fun u m => List.mem_append_left _ m⟩
        · obtain ⟨us', e, sub⟩ := runs_part m er
          exact ⟨us', e, fun u m => List.mem_append_right _ (sub u m)⟩

theorem offers_sound {p : Prog} {f : Nat} {v : V} : ∀ {k n i env a ws}, n ≤ budget → nth env i = some v →
    offers p f k i a = true → run p n env a = .done ws false → Contains p f v ws
  | 0, _, _, _, _, _, _, _, h, _ => by cases h
  | k + 1, 0, _, _, _, _, _, _, _, ran => by cases ran
  | k + 1, n + 1, i, env, a, ws, le, at_, h, ran => by
    have le' : n ≤ budget := Nat.le_of_succ_le le
    unfold offers at h
    split at h
    · rename_i as
      obtain ⟨a, m, h⟩ := List.any_eq_true.mp h
      obtain ⟨us, e, sub⟩ := runs_part (f := fun a => run p n env a) m ran
      obtain ⟨vs, r, sub'⟩ := offers_sound le' at_ h e
      exact ⟨vs, r, fun u m => sub u (sub' u m)⟩
    · rename_i e a
      change Run.after (eval p n env e) (fun v => run p n (v :: env) a) = _ at ran
      cases ev : eval p n env e with
      | ok u =>
        rw [ev] at ran
        exact offers_sound (i := i + 1) (env := u :: env) le' at_ h ran
      | fault => rw [ev] at ran; cases ran
      | gap => rw [ev] at ran; cases ran
    · rename_i g j
      simp only [Bool.and_eq_true, Bool.or_eq_true] at h
      cases Nat.eq_of_beq_eq_true h.1
      have ran' := run_mono le ran
      have same : run p budget env (.call g [.var i]) = run p budget [v] (.call g [.var 0]) := by
        rw [show budget = budget - 2 + 2 from rfl]
        change rnCall p (interp p (budget - 2 + 1)) env g [.var i] = rnCall p (interp p (budget - 2 + 1)) [v] g [.var 0]
        unfold rnCall
        simp only [evals, show (interp p (budget - 2 + 1)).ev env (.var i) = .ok v from var_at at_,
          show (interp p (budget - 2 + 1)).ev [v] (.var 0) = .ok v from var_at rfl]
      rw [same] at ran'
      rcases h.2 with e | h
      · cases Nat.eq_of_beq_eq_true e
        exact ⟨ws, ran', fun _ m => m⟩
      · split at h <;> try contradiction
        rename_i b found
        rw [show budget = budget - 2 + 2 from rfl] at ran'
        change rnCall p (interp p (budget - 2 + 1)) [v] g [.var 0] = _ at ran'
        unfold rnCall at ran'
        simp only [evals, show (interp p (budget - 2 + 1)).ev [v] (.var 0) = .ok v from var_at rfl, Run.after, found] at ran'
        change run p (budget - 2 + 1) [v] b = _ at ran'
        exact offers_sound (i := 0) (by decide) rfl h ran'
    · cases h

/-! ## The check -/

/-- A certificate for an action, with what fills its holes. -/
structure Track (δ : Type) where
  run : Cert (Case δ)
  subs : Subs (Case δ) := []

structure RankCert where
  rest : Track Rest
  near : Track Close
  help : Track Lower

/-- The parts from `p` to `q` of the groups from `a` to `b` are checked, as in `edgeRun`. -/
def restRun (c : Context) (h : Hint) (r : Ranked) (t : RankCert) (a b p q : Nat) : Bool :=
  let T := tables c.base.prog h
  check T (restGoal T c r) (filled T (restGoal T c r) t.rest.subs a b p q) deep (source c h) [] budget [h.shape]
    (.ret (.var 0)) t.rest.run

def nearRun (c : Context) (h : Hint) (r : Ranked) (t : RankCert) (a b p q : Nat) : Bool :=
  let T := tables c.base.prog h
  check T (pairGoal T (closes T c r)) (filled T (pairGoal T (closes T c r)) t.near.subs a b p q) deep (source c h) []
    (budget + 1) [h.shape] (paired c.base.next) t.near.run

def helpRun (c : Context) (h : Hint) (r : Ranked) (t : RankCert) (a b p q : Nat) : Bool :=
  let T := tables c.base.prog h
  check T (pairGoal T (lowers T c r)) (filled T (pairGoal T (lowers T c r)) t.help.subs a b p q) deep (source c h) []
    (budget + 1) [h.shape] (paired r.helper) t.help.run

theorem restRun_groups {c h r t a b d p q} (l : restRun c h r t a b p q = true) (k : restRun c h r t b d p q = true) :
    restRun c h r t a d p q = true := check_meet groups_join l k
theorem restRun_parts {c h r t a b p q s} (l : restRun c h r t a b p q = true) (k : restRun c h r t a b q s = true) :
    restRun c h r t a b p s = true := check_meet parts_join l k
theorem nearRun_groups {c h r t a b d p q} (l : nearRun c h r t a b p q = true) (k : nearRun c h r t b d p q = true) :
    nearRun c h r t a d p q = true := check_meet groups_join l k
theorem nearRun_parts {c h r t a b p q s} (l : nearRun c h r t a b p q = true) (k : nearRun c h r t a b q s = true) :
    nearRun c h r t a b p s = true := check_meet parts_join l k
theorem helpRun_groups {c h r t a b d p q} (l : helpRun c h r t a b p q = true) (k : helpRun c h r t b d p q = true) :
    helpRun c h r t a d p q = true := check_meet groups_join l k
theorem helpRun_parts {c h r t a b p q s} (l : helpRun c h r t a b p q = true) (k : helpRun c h r t a b q s = true) :
    helpRun c h r t a b p s = true := check_meet parts_join l k

/-- Every piece of a run is there. -/
theorem all_of {δ} {f : Nat → Nat → Nat → Nat → Bool} {subs : Subs δ} {n m} (run : f 0 n 0 m = true)
    (sizes : (Nat.beq subs.length n && Nat.beq (longest subs) m) = true) :
    f 0 subs.length 0 (longest subs) = true := by
  simp only [Bool.and_eq_true] at sizes
  cases Nat.eq_of_beq_eq_true sizes.1
  cases Nat.eq_of_beq_eq_true sizes.2
  exact run

structure RankCheck (c : Context) (h : Hint) (r : Ranked) (t : RankCert) : Prop where
  rest : restRun c h r t 0 t.rest.subs.length 0 (longest t.rest.subs) = true
  near : nearRun c h r t 0 t.near.subs.length 0 (longest t.near.subs) = true
  help : helpRun c h r t 0 t.help.subs.length 0 (longest t.help.subs) = true
  part : offers c.base.prog r.helper deep 0 (.call c.base.next [.var 0]) = true

theorem edges_of {c : Context} {raw v ws f} (h : c.base.look v = .ok (ws, f)) :
    (Loads.startAt c raw).base.edges v = dedup ws := by
  have : (Loads.startAt c raw).base.look v = .ok (ws, f) := h
  unfold Program.edges
  rw [this]

/-- A state without a failure has a step that runs through. -/
theorem look_clean {p : Program} {v ws} (h : p.look v = .ok (ws, none)) : p.transition v = .done ws false := by
  obtain ⟨b, ran⟩ := look_ran h
  cases b with
  | false => exact ran
  | true =>
    unfold Program.look at h
    rw [ran] at h
    dsimp only at h
    split at h
    · cases h
    · simp at h

/-- If the pairs run through, so does the action, and they are its states with the source. -/
theorem paired_back {p : Prog} {n v us} (h : run p (budget + 1) [v] (paired n) = .done us false) :
    ∃ ws, run p budget [v] (.call n [.var 0]) = .done ws false ∧ us = ws.map fun w => .con 0 [v, w] := by
  let q : Program := ⟨.full, p, n, [], .never, false, false, none, []⟩
  have at_ : q.transition v = run p budget [v] (.call n [.var 0]) := transition_var
  cases r : run p budget [v] (.call n [.var 0]) with
  | gap g =>
    have : run p (budget + 1) [v] (paired n) = .gap g := by
      change rnBind (run p budget) _ _ (run p budget _ (.call n [.var 0])) = _
      rw [r]
      rfl
    cases this.symm.trans h
  | done ws f =>
    have same := (paired_run (p := q) (at_.trans r)).symm.trans h
    injection same with same clean
    exact ⟨ws, clean ▸ rfl, same.symm⟩

theorem after_var {r : Ranked} {c : Context} {v} :
    r.after c v = (run c.base.prog budget [v] (.call r.helper [.var 0])).whole := by
  unfold Ranked.after
  rw [show budget = budget - 2 + 2 from rfl]
  rfl

/-- **Everything that the ranking owes**, of every state of the invariant. `t` and `h` are untrusted. The starts of `c`
do not matter. -/
theorem owes {c : Context} {h : Hint} {r : Ranked} {t : RankCert} {raw} (linked : h.steps = r.table)
    (ok : RankCheck c h r t)
    (clean : ∀ v, c.lets none v = .ok true → h.Inv (tables c.base.prog h) v →
      ∃ ws, c.base.look v = .ok (ws, none))
    (inside : ∀ v, (Loads.startAt c raw).Within v → h.Inv (tables c.base.prog h) v) :
    r.Owes (Loads.startAt c raw) := by
  have valid : ∀ v, (Loads.startAt c raw).Within v → ∃ ρ, h.shape.inst ρ = v ∧
      (source c h).Valid (tables c.base.prog h) ρ := by
    intro v w
    have ok := lets_starts.symm.trans (within_lets w)
    obtain ⟨⟨_, sat, rfl⟩, preds⟩ := inside v w
    obtain ⟨ρ, sat, same⟩ := room_sat sat
    rw [← same] at ok preds
    exact ⟨ρ, same, source_valid sat ok preds⟩
  have rest : ∀ v, (Loads.startAt c raw).Within v → Rested c r v := by
    intro v w
    obtain ⟨ρ, rfl, valid⟩ := valid v w
    obtain ⟨us, ran, each⟩ := filled_sound (restGoal_sound (T := tables c.base.prog h) (c := c) linked) valid ok.rest
    have one : run c.base.prog budget [h.shape.inst ρ] (.ret (.var 0)) = .done [h.shape.inst ρ] false := by
      rw [show budget = budget - 2 + 2 from rfl]
      rfl
    cases one.symm.trans ran
    exact each _ List.mem_cons_self
  have help : ∀ v, (Loads.startAt c raw).Within v → ∃ ws, r.after (Loads.startAt c raw) v = .ok ws ∧
      run c.base.prog budget [v] (.call r.helper [.var 0]) = .done ws false ∧ ∀ w ∈ ws, Lowers c r v w := by
    intro v w
    obtain ⟨ρ, rfl, valid⟩ := valid v w
    obtain ⟨us, ran, each⟩ := filled_sound (pairGoal_sound (P := Lowers c r)
      (lowers_sound (T := tables c.base.prog h) rfl linked)) valid ok.help
    obtain ⟨ws, alone, rfl⟩ := paired_back (p := c.base.prog) ran
    refine ⟨ws, ?_, alone, fun w m => ?_⟩
    · rw [after_var]
      change (run c.base.prog budget _ _).whole = _
      rw [alone]
      rfl
    · obtain ⟨i, a, b, e, low⟩ := each _ (List.mem_map_of_mem m)
      cases e
      exact low
  have near : ∀ v w, (Loads.startAt c raw).Within v → (Loads.startAt c raw).Goes v w → v = w ∨ Near r v w := by
    intro v w i goes
    obtain ⟨ws, look⟩ := clean v (lets_starts.symm.trans (within_lets i)) (inside v i)
    have ran := look_clean look
    have m : w ∈ ws := mem_dedup.mp (edges_of look ▸ goes.1)
    obtain ⟨ρ, rfl, valid⟩ := valid v i
    obtain ⟨us, ran', each⟩ := filled_sound (pairGoal_sound (P := Closes c r)
      (closes_sound (T := tables c.base.prog h) rfl linked)) valid ok.near
    cases (paired_run ran).symm.trans ran'
    obtain ⟨_, a, b, e, close⟩ := each _ (List.mem_map_of_mem m)
    cases e
    rcases close with same | out | near
    · exact .inl same
    · cases (lets_starts.symm.trans goes.2).symm.trans out
    · exact .inr near
  have moved : ∀ v w, (Loads.startAt c raw).Within v → r.Moves (Loads.startAt c raw) v w →
      c.lets (some v) w = .ok true ∧ Down r v w := by
    rintro v w i ⟨other, ws, e, m⟩
    obtain ⟨ws', e', _, each⟩ := help v i
    cases e.symm.trans e'
    exact (each w m).resolve_left other
  exact {
    answers := fun v i => (rest v i).answers
    runs := fun v i => let ⟨ws, e, _⟩ := help v i; ⟨ws, e⟩
    natural := fun v i => (rest v i).natural
    node := fun v i w => by
      obtain ⟨ws, e, ran, _⟩ := help v i
      obtain ⟨w', m, other⟩ := (rest v i).moves w ws false ran
      have move : r.Moves (Loads.startAt c raw) v w' := ⟨other, ws, e, m⟩
      exact ⟨w', move, lets_starts.trans (moved v w' i move).1⟩
    edge := fun v w i goes a b => by
      by_cases helps : r.Helps (Loads.startAt c raw) v w
      · obtain ⟨x, y, ex, ey, lt⟩ := (moved v w i helps.1).2 a b
        exact ⟨x, y, ex, ey, Int.le_of_lt lt, fun _ => lt⟩
      · rcases near v w i goes with rfl | close
        · obtain ⟨z, e, _⟩ := (rest v i).natural a
          exact ⟨z, z, e, e, Int.le_refl _, fun k => absurd k helps⟩
        · obtain ⟨x, y, ex, ey, le⟩ := close.2 a b
          exact ⟨x, y, ex, ey, le, fun k => absurd k helps⟩
    stay := fun v w i goes p => by
      rcases near v w i goes with rfl | close
      · exact .inl p
      · exact close.1 p
    sub := fun v w i move => by
      obtain ⟨_, us, e, m⟩ := move
      obtain ⟨ws, look⟩ := clean v (lets_starts.symm.trans (within_lets i)) (inside v i)
      obtain ⟨us', ran', sub⟩ := offers_sound (Nat.le_refl _) rfl ok.part (transition_var.symm.trans (look_clean look))
      rw [after_var] at e
      cases (show (run c.base.prog budget [v] (.call r.helper [.var 0])).whole = _ from e).symm.trans
        (congrArg Run.whole ran')
      rw [edges_of look]
      exact mem_dedup.mpr (sub w m)
    agree := fun v i ⟨w, move⟩ => ⟨w, move, lets_starts.trans (moved v w i move).1⟩ }

/-! ## The theorem -/

/-- The model is safe within its constraints and the stated scope, and ranking `k` proves its property. The hint and
every certificate are untrusted. `quots` are the quotients of the source state that the ranking asks for. The safety
proof has its own. -/
theorem live {g m k scope i rs r} {c : Context} (h : Hint) {frames cert pick subs t} (quots : List (Int × Atom))
    {u : RankCert} (around : Loads.AroundC g m c i) (same : c.base.scope = scope)
    (starts : startCheck c h i frames cert pick subs = true) (body : stepCheck c h t = true)
    (read : rankedOf g m k = .ok (rs, r)) (linked : h.steps = r.table) (ok : RankCheck c { h with quots } r u) :
    LiveK g m k scope := by
  obtain ⟨raw, _, _, bound, states, inside⟩ := covers h around same starts body
  refine liveK_of_safeC bound read ⟨_, bound, states⟩ (owes (h := { h with quots }) linked ok (fun v within inv => ?_) inside)
  obtain ⟨ws, look, _⟩ := step_sound body within inv
  exact ⟨ws, look⟩

/-! ## Reading the source for a proof file -/

open Lean Elab
deriving instance ToExpr for RankEntry
deriving instance ToExpr for Rankings
deriving instance ToExpr for RankSource
deriving instance ToExpr for Ranked

/-- What the source says of its rankings, and the one with this number, linked. -/
elab "ranked% " path:str model:str k:num : term => do
  match rankedOf (← graphFile path.getString) model.getString k.getNat with
  | .ok e => pure (toExpr e)
  | .error (.admission w) => throwError w
  | .error _ => throwError "the ranking does not load"

end F0.V11.Sym
