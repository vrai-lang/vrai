import ProgressWindow
import RankSym

/-!
# Progress by a symbolic invariant, from a proposed region, rank and helpful clause

A property of `V11Temporal` is split into duties (`dutyOf`), which are read from its formula and from nothing else. A
duty that something comes true later takes a `Measure`: three functions of the hint's own program, for a region of
states, a rank and the clause that helps. The kernel then follows the actions from an arbitrary state of the
invariant that `Sym.covers` proves, and lists no state:

- `entry`: where the duty begins, the goal is true already or the state is in the region;
- `rest`: in the region and before the goal, the rank is no less than 0 and the action of the clause that helps has a
  path to another state;
- `near` follows `next`: a step reaches the goal, or stays in the region and lowers the rank or keeps rank and clause;
- `falls` follows the action of each clause: where it is the one that helps, it reaches the goal or lowers the rank.
- For eventual stability, `preserveTask` checks the goal on both ends of every step of `next`.

Two checks belong to the model and to no duty. `serves` follows the action of each clause and finds each change among the
steps of `next`, so that a fair behavior goes on from every state. `answers` shows that no atom faults.

The hint, the measures and every certificate are untrusted.
-/

namespace F0.V11.Progress
open F0.V11.Sym
open SourceSem (Res Gap)

/-! ## Three programs at once -/

/-- The action that is followed runs on `m`: the program of the model, or that of its fairness. The predicates of the hint and
its measures run on the hint's program, and the atoms of a property on their own. -/
def views (m : Prog) (h : Hint) (s : Prog) : Tables
  | .model => m
  | .hint => h.q
  | .steps => s

/-- Nothing of the invariant depends on which program is followed: the model has no constraints, and the predicates are
those of the hint. -/
def hinted (c : Context) (h : Hint) : Bool := c.constraints.isEmpty && h.preds.all (·.1.same .hint)

theorem inside_valid {c : Context} {h : Hint} {v m s} (ok : hinted c h = true)
    (inv : h.Inv (tables c.base.prog h) v) :
    ∃ ρ, h.shape.inst ρ = v ∧ (source c h).Valid (views m h s) ρ := by
  simp only [hinted, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨⟨_, sat, rfl⟩, preds⟩ := inv
  obtain ⟨ρ, sat, same⟩ := room_sat sat
  refine ⟨ρ, same, sat, fun g m => ?_⟩
  simp only [source, List.mem_map, List.mem_append] at m
  obtain ⟨⟨tb, n⟩, m, rfl⟩ := m
  rcases m with m | m
  · have none_ : limits c = [] := by
      simp [limits, native, Context.filters, List.isEmpty_iff.mp ok.1]
    rw [none_] at m
    cases m
  · have hint := table_same (ok.2 _ m)
    dsimp only at hint
    subst hint
    rw [testHyp_iff, same]
    simpa only [Tests, tables, views] using preds _ m

/-! ## Expressions -/

/-- The expression gives `b` on every assignment, over one of the programs. -/
def tells (T : Tables) (tb : Table) (b : Bool) (x : Ctx) (env : List Sv) (e : Core) (t : Total) : Bool :=
  t.check T tb deep (some b) x budget env e

theorem tells_sound {T : Tables} {tb b x env e t ρ} (v : x.Valid T ρ) (h : tells T tb b x env e t = true) :
    eval (T tb) budget (env.map (Sv.inst ρ)) e = .ok (.bool b) := by
  obtain ⟨d, k, w⟩ := total_sound h ρ v
  cases beqBool_iff.mp w
  exact k

theorem ite_ok {p : Prog} {n env c a b v} (h : eval p (n + 1) env (.ite c a b) = .ok v) :
    (eval p n env c = .ok (.bool true) ∧ eval p n env a = .ok v) ∨
      (eval p n env c = .ok (.bool false) ∧ eval p n env b = .ok v) := by
  change onBool (eval p n env c) (fun _ => eval p n env a) (fun _ => eval p n env b) _ _ = _ at h
  unfold onBool at h
  split at h <;> first | contradiction | (rename_i e; first | exact .inl ⟨e, h⟩ | exact .inr ⟨e, h⟩)

theorem not_ok {p : Prog} {n env e b} (h : eval p (n + 1) env (.op .not [e]) = .ok (.bool b)) :
    eval p n env e = .ok (.bool !b) := by
  change (evals (eval p n env) [e]).bind (apply .not) = _ at h
  simp only [evals] at h
  cases r : eval p n env e with
  | ok x =>
    simp only [r, Res.bind] at h
    cases x <;> cases h
    simp
  | _ => simp [r, Res.bind] at h

theorem eq_ok {p : Prog} {n env a b} (h : eval p (n + 1) env (.op .eq [a, b]) = .ok (.bool true)) :
    ∃ x, eval p n env a = .ok x ∧ eval p n env b = .ok x := by
  change (evals (eval p n env) [a, b]).bind (apply .eq) = _ at h
  simp only [evals] at h
  cases ea : eval p n env a with
  | ok x =>
    cases eb : eval p n env b with
    | ok y =>
      simp only [ea, eb, Res.bind] at h
      have same : x.same y = true := V.bool.inj (Res.ok.inj h)
      exact ⟨x, rfl, by rw [same_iff.mp same]⟩
    | _ => simp [ea, eb, Res.bind] at h
  | _ => simp [ea, Res.bind] at h

/-! ## Formulas about one state -/

/-- The expression for a state formula, given the expression for each atom. -/
def coreWith (atom : Nat → Core) : Form Nat → Core
  | .atom a => atom a
  | .not p => .op .not [coreWith atom p]
  | .and p q => .ite (coreWith atom p) (coreWith atom q) (.lit (.bool false))
  | .or p q => .ite (coreWith atom p) (.lit (.bool true)) (coreWith atom q)
  | .implies p q => .ite (coreWith atom p) (coreWith atom q) (.lit (.bool true))
  | .always _ | .eventually _ | .leadsTo _ _ => .unused

/-- The formula as an expression over the program of its atoms, on the state in variable `i`. -/
def coreAt (i : Nat) : Form Nat → Core := coreWith fun a => .call a [.var i]

/-- The formula holds at a state. An atom that faults is not true, as in `JudgedT.Sat`. -/
def At (j : JudgedT) (p : Form Nat) (v : V) : Prop := p.Sat (fun i v => j.truth i v = .ok true) (fun _ => v) 0

theorem core_means {j : JudgedT} : ∀ {p : Form Nat} {n env i v b}, n ≤ budget → nth env i = some v →
    eval j.table n env (coreAt i p) = .ok (.bool b) → (At j p v ↔ b = true)
  | .atom a, n, env, i, v, b, le, at_, h => by
    have : j.truth a v = .ok b := by simp only [JudgedT.truth, call_at le at_ h]
    simp only [At, Form.Sat, this, Res.ok.injEq]
  | .not p, 0, _, _, _, _, _, _, h => by cases h
  | .not p, n + 1, env, i, v, b, le, at_, h => by
    have ih := core_means (Nat.le_of_succ_le le) at_ (not_ok h)
    change ¬ At j p v ↔ _
    rw [ih]
    cases b <;> simp
  | .and p q, 0, _, _, _, _, _, _, h => by cases h
  | .and p q, n + 1, env, i, v, b, le, at_, h => by
    change At j p v ∧ At j q v ↔ _
    rcases ite_ok h with ⟨c, h⟩ | ⟨c, h⟩
    · rw [core_means (Nat.le_of_succ_le le) at_ c, core_means (Nat.le_of_succ_le le) at_ h]
      simp
    · rw [core_means (Nat.le_of_succ_le le) at_ c]
      cases n with
      | zero => cases h
      | succ n => cases h; simp
  | .or p q, 0, _, _, _, _, _, _, h => by cases h
  | .or p q, n + 1, env, i, v, b, le, at_, h => by
    change At j p v ∨ At j q v ↔ _
    rcases ite_ok h with ⟨c, h⟩ | ⟨c, h⟩
    · rw [core_means (Nat.le_of_succ_le le) at_ c]
      cases n with
      | zero => cases h
      | succ n => cases h; simp
    · rw [core_means (Nat.le_of_succ_le le) at_ c, core_means (Nat.le_of_succ_le le) at_ h]
      simp
  | .implies p q, 0, _, _, _, _, _, _, h => by cases h
  | .implies p q, n + 1, env, i, v, b, le, at_, h => by
    change (At j p v → At j q v) ↔ _
    rcases ite_ok h with ⟨c, h⟩ | ⟨c, h⟩
    · rw [core_means (Nat.le_of_succ_le le) at_ c, core_means (Nat.le_of_succ_le le) at_ h]
      simp
    · rw [core_means (Nat.le_of_succ_le le) at_ c]
      cases n with
      | zero => cases h
      | succ n => cases h; simp
  | .always _, 0, _, _, _, _, _, _, h | .always _, _ + 1, _, _, _, _, _, _, h => by cases h
  | .eventually _, 0, _, _, _, _, _, _, h | .eventually _, _ + 1, _, _, _, _, _, _, h => by cases h
  | .leadsTo _ _, 0, _, _, _, _, _, _, h | .leadsTo _ _, _ + 1, _, _, _, _, _, _, h => by cases h

theorem at_run {j : JudgedT} {p : Form Nat} {σ : Nat → V} {n} (still : p.still = true) :
    At j p (σ n) ↔ p.Sat (fun i v => j.truth i v = .ok true) σ n :=
  Form.sat_still (σ := fun _ => σ n) (n := 0) rfl still

/-! ## Duties -/

/-- What one part of a property asks: where `given` holds, `goal` holds, now or from there on. It asks so of every place of a
behavior, or of the first alone. -/
structure Duty where
  every : Bool
  given : Option (Form Nat)
  goal : Form Nat
  later : Bool
  persistent : Bool

/-- The duty of a part of a formula. Other shapes have none, and a property with such a part is not proved here. -/
def dutyOf : Form Nat → Option Duty
  | .leadsTo p (.always q) => if p.still && q.still then some ⟨true, some p, q, true, true⟩ else none
  | .leadsTo p q => if p.still && q.still then some ⟨true, some p, q, true, false⟩ else none
  | .eventually (.always q) => if q.still then some ⟨false, none, q, true, true⟩ else none
  | .eventually q => if q.still then some ⟨false, none, q, true, false⟩ else none
  | .implies (.always p) (.eventually q) =>
    if p.still && q.still then some ⟨false, none, .implies p q, true, false⟩ else none
  | .implies p (.eventually q) => if p.still && q.still then some ⟨false, some p, q, true, false⟩ else none
  | .implies p (.always q) => if p.still && q.still then some ⟨false, some p, q, false, true⟩ else none
  | .always (.eventually q) => if q.still then some ⟨true, none, q, true, false⟩ else none
  | .always (.implies p (.always q)) => if p.still && q.still then some ⟨true, some p, q, false, true⟩ else none
  | .always (.implies p (.eventually (.always q))) =>
    if p.still && q.still then some ⟨true, some p, q, true, true⟩ else none
  | .always (.implies p (.eventually q)) => if p.still && q.still then some ⟨true, some p, q, true, false⟩ else none
  | .always p => if p.still then some ⟨true, none, p, false, false⟩ else none
  | p => if p.still then some ⟨false, none, p, false, false⟩ else none

def Duty.Given (j : JudgedT) (d : Duty) (v : V) : Prop := ∀ p, d.given = some p → At j p v

def Duty.ReachedGoal (j : JudgedT) (d : Duty) (σ : Nat → V) (n : Nat) : Prop :=
  At j d.goal (σ n) ∧ (d.persistent = true → ∀ m, n ≤ m → At j d.goal (σ m))

def Duty.Met (j : JudgedT) (d : Duty) (σ : Nat → V) : Prop :=
  ∀ n, (d.every = true ∨ n = 0) → d.Given j (σ n) →
    (d.later = false ∧ d.ReachedGoal j σ n) ∨
    (d.later = true ∧ ∃ m, n ≤ m ∧ d.ReachedGoal j σ m)

private theorem leads_to_always {j : JudgedT} {p q : Form Nat} {σ}
    (still : p.still = true ∧ q.still = true) (met : Duty.Met j ⟨true, some p, q, true, true⟩ σ) :
    (Form.leadsTo p (.always q)).Sat (fun i v => j.truth i v = .ok true) σ 0 := by
  intro m _ given
  rcases met m (.inl rfl) (by rintro _ ⟨⟩; exact (at_run still.1).mpr given) with ⟨no, _⟩ | ⟨_, k, le, _, kept⟩
  · cases no
  · exact ⟨k, le, fun n after => (at_run still.2).mp (kept rfl n after)⟩

/-- **The translation is right.** Who meets the duty of a part satisfies the part. -/
theorem duty_sat {j : JudgedT} {p : Form Nat} {d σ} (h : dutyOf p = some d) (met : d.Met j σ) :
    p.Sat (fun i v => j.truth i v = .ok true) σ 0 := by
  unfold dutyOf at h
  split at h <;> split at h <;> cases h <;> rename_i still
  all_goals try simp only [Bool.and_eq_true] at still
  · exact leads_to_always still met
  · intro m _ given
    rcases met m (.inl rfl) (by rintro _ ⟨⟩; exact (at_run still.1).mpr given) with ⟨no, _⟩ | ⟨_, k, le, goal, _⟩
    · cases no
    · exact ⟨k, le, (at_run still.2).mp goal⟩
  · rcases met 0 (.inr rfl) (by rintro _ ⟨⟩) with ⟨no, _⟩ | ⟨_, k, le, _, kept⟩
    · cases no
    · exact ⟨k, le, fun m after => (at_run still).mp (kept rfl m after)⟩
  · rcases met 0 (.inr rfl) (by rintro _ ⟨⟩) with ⟨no, _⟩ | ⟨_, k, le, goal, _⟩
    · cases no
    · exact ⟨k, le, (at_run still).mp goal⟩
  · intro throughout
    rcases met 0 (.inr rfl) (by rintro _ ⟨⟩) with ⟨no, _⟩ | ⟨_, k, le, goal, _⟩
    · cases no
    · exact ⟨k, le, (at_run still.2).mp (goal ((at_run still.1).mpr (throughout k le)))⟩
  · intro given
    rcases met 0 (.inr rfl) (by rintro _ ⟨⟩; exact (at_run still.1).mpr given) with ⟨no, _⟩ | ⟨_, k, le, goal, _⟩
    · cases no
    · exact ⟨k, le, (at_run still.2).mp goal⟩
  · intro given m le
    rcases met 0 (.inr rfl) (by rintro _ ⟨⟩; exact (at_run still.1).mpr given) with ⟨_, _, all⟩ | ⟨no, _⟩
    · exact (at_run still.2).mp (all rfl m le)
    · cases no
  · intro m _
    rcases met m (.inl rfl) (by rintro _ ⟨⟩) with ⟨no, _⟩ | ⟨_, k, le, goal, _⟩
    · cases no
    · exact ⟨k, le, (at_run still).mp goal⟩
  · intro m _ given n after
    rcases met m (.inl rfl) (by rintro _ ⟨⟩; exact (at_run still.1).mpr given) with ⟨_, _, kept⟩ | ⟨no, _⟩
    · exact (at_run still.2).mp (kept rfl n after)
    · cases no
  · exact leads_to_always still met
  · intro m _ given
    rcases met m (.inl rfl) (by rintro _ ⟨⟩; exact (at_run still.1).mpr given) with ⟨no, _⟩ | ⟨_, k, le, goal, _⟩
    · cases no
    · exact ⟨k, le, (at_run still.2).mp goal⟩
  · intro m _
    rcases met m (.inl rfl) (by rintro _ ⟨⟩) with ⟨_, goal, _⟩ | ⟨no, _⟩
    · exact (at_run still).mp goal
    · cases no
  · rcases met 0 (.inr rfl) (by rintro _ ⟨⟩) with ⟨_, goal, _⟩ | ⟨no, _⟩
    · exact (at_run still).mp goal
    · cases no

/-! ## Measures -/

/-- What a proposer gives for one duty, by the numbers of functions of the hint's program, each of one state: a region (a
Boolean), a rank (an integer) and the place of the clause that helps, counted from 0 in the fairness of the model. -/
structure Measure where
  region : Nat
  rank : Nat
  helper : Nat

def value (q : Prog) (f : Nat) (v : V) : Res V := eval q budget [] (.call f [.lit v])

def natOf : Res V → Nat
  | .ok (.int z) => z.toNat
  | _ => 0

section
variable (r : Measure)

def yes : Core := .lit (.bool true)
def no : Core := .lit (.bool false)
def on (f i : Nat) : Core := .call f [.var i]

/-- In the region the rank is no less than 0 and clause `k` helps. -/
def readyCore (k : Nat) : Core :=
  .ite (on r.region 0) (.ite (.op (.rel .le) [.lit (.int 0), on r.rank 0]) (.op .eq [on r.helper 0, .lit (.int k)]) no) yes

/-- A step from the region stays there. It lowers the rank, or it keeps the rank and the clause. -/
def nearCore : Core :=
  .ite (on r.region 0) (.ite (on r.region 1) (.ite (.op (.rel .lt) [on r.rank 1, on r.rank 0]) yes
    (.ite (.op .eq [on r.rank 1, on r.rank 0]) (.op .eq [on r.helper 1, on r.helper 0]) no)) no) yes

/-- A step from the region, where clause `k` helps, lowers the rank. -/
def fallCore (k : Nat) : Core :=
  .ite (on r.region 0) (.ite (.op .eq [on r.helper 0, .lit (.int k)]) (.op (.rel .lt) [on r.rank 1, on r.rank 0]) yes) yes
end

def Measure.In (q : Prog) (r : Measure) (v : V) : Prop := value q r.region v = .ok (.bool true)

def Lower (q : Prog) (r : Measure) (v w : V) : Prop :=
  ∃ x y, value q r.rank v = .ok (.int x) ∧ value q r.rank w = .ok (.int y) ∧ y < x

section
variable {q : Prog} {r : Measure} {v w : V} {k : Nat}

theorem on_value {n env f i u x} (le : n ≤ budget) (at_ : nth env i = some u)
    (h : eval q n env (on f i) = .ok x) : value q f u = .ok x := call_at le at_ h

theorem lit_ok {n env u x} (h : eval q n env (.lit u) = .ok x) : x = u := by
  cases n with
  | zero => cases h
  | succ n => cases h; rfl

theorem lower_of {n} (le : n + 1 ≤ budget)
    (h : eval q (n + 1) [v, w] (.op (.rel .lt) [on r.rank 1, on r.rank 0]) = .ok (.bool true)) : Lower q r v w := by
  obtain ⟨y, x, ey, ex, lt⟩ := ints_of h
  exact ⟨x, y, on_value (Nat.le_of_succ_le le) rfl ex, on_value (Nat.le_of_succ_le le) rfl ey,
    ilt_iff.mp (V.bool.inj (Res.ok.inj lt))⟩

theorem ready_means (h : eval q budget [v] (readyCore r k) = .ok (.bool true)) (i : r.In q v) :
    (∃ z, value q r.rank v = .ok (.int z) ∧ 0 ≤ z) ∧ value q r.helper v = .ok (.int k) := by
  rcases ite_ok (n := budget - 1) h with ⟨_, h⟩ | ⟨out, _⟩
  · rcases ite_ok (n := budget - 2) h with ⟨low, h⟩ | ⟨_, h⟩
    · obtain ⟨x, z, ex, ez, le⟩ := ints_of (n := budget - 3) low
      cases lit_ok ex
      obtain ⟨u, eu, ek⟩ := eq_ok (n := budget - 3) h
      cases lit_ok ek
      exact ⟨⟨z, on_value (by decide) rfl ez, ile_iff.mp (V.bool.inj (Res.ok.inj le))⟩,
        on_value (by decide) rfl eu⟩
    · cases lit_ok h
  · cases i.symm.trans (on_value (by decide) rfl out)

theorem near_means (h : eval q budget [v, w] (nearCore r) = .ok (.bool true)) (i : r.In q v) :
    r.In q w ∧ (Lower q r v w ∨ (value q r.rank w = value q r.rank v ∧ value q r.helper w = value q r.helper v)) := by
  rcases ite_ok (n := budget - 1) h with ⟨_, h⟩ | ⟨out, _⟩
  · rcases ite_ok (n := budget - 2) h with ⟨stays, h⟩ | ⟨_, h⟩
    · refine ⟨on_value (by decide) rfl stays, ?_⟩
      rcases ite_ok (n := budget - 3) h with ⟨lt, _⟩ | ⟨_, h⟩
      · exact .inl (lower_of (n := budget - 4) (by decide) lt)
      · rcases ite_ok (n := budget - 4) h with ⟨eq, h⟩ | ⟨_, h⟩
        · obtain ⟨x, ex, ey⟩ := eq_ok (n := budget - 5) eq
          obtain ⟨y, hx, hy⟩ := eq_ok (n := budget - 5) h
          exact .inr ⟨(on_value (by decide) rfl ex).trans (on_value (by decide) rfl ey).symm,
            (on_value (by decide) rfl hx).trans (on_value (by decide) rfl hy).symm⟩
        · cases lit_ok h
    · cases lit_ok h
  · cases i.symm.trans (on_value (by decide) rfl out)

theorem fall_means (h : eval q budget [v, w] (fallCore r k) = .ok (.bool true)) (i : r.In q v)
    (helps : value q r.helper v = .ok (.int k)) : Lower q r v w := by
  rcases ite_ok (n := budget - 1) h with ⟨_, h⟩ | ⟨out, _⟩
  · change eval q (budget - 2 + 1) _ _ = _ at h
    rcases ite_ok (n := budget - 2) h with ⟨_, h⟩ | ⟨other, _⟩
    · exact lower_of (n := budget - 3) (by decide) h
    · exfalso
      change (evals (eval q (budget - 3) [v, w]) [on r.helper 0, .lit (.int k)]).bind (apply .eq) = _ at other
      simp only [evals] at other
      cases e : eval q (budget - 3) [v, w] (on r.helper 0) with
      | ok x =>
        cases (on_value (by decide) rfl e).symm.trans helps
        rw [e] at other
        have : ((V.int k).same (.int k)) = false := V.bool.inj (Res.ok.inj other)
        rw [same_iff.mpr rfl] at this
        cases this
      | _ => simp [e, Res.bind] at other
  · cases i.symm.trans (on_value (by decide) rfl out)
end

/-! ## Certificates -/

/-- Why a step is in order. -/
inductive Reason where
  /-- The state stays as it is. -/
  | same
  /-- The goal is true before the step. -/
  | past (t : Total)
  /-- The goal is true after it. -/
  | goal (t : Total)
  /-- What is asked of the measure holds. -/
  | measured (t : Total)

/-- Why a state is in order by itself. -/
inductive Rest where
  | past (t : Total)
  /-- It is not in the region. -/
  | away (t : Total)
  /-- Clause `k` helps, and the path is one of its action to another state. -/
  | ready (k : Nat) (t : Total) (path : List Pick)

/-- Where a duty begins. -/
inductive Opening where
  /-- What is given does not hold. -/
  | vacuous (t : Total)
  | now (t : Total)
  | inside (t : Total)

/-- Why a change that a clause makes is one of the model. -/
inductive Serve where
  | same
  /-- The path of `next` that gives it. -/
  | path (ps : List Pick)

section
variable (T : Tables)

def reasons (goal : Form Nat) (e : Core) (a s : Sv) (x : Ctx) : Reason → Bool
  | .same => x.cube.equal a s
  | .past t => tells T .steps true x [a] (coreAt 0 goal) t
  | .goal t => tells T .steps true x [s] (coreAt 0 goal) t
  | .measured t => tells T .hint true x [a, s] e t

/-- The two terms have no value in common. -/
def differ (c : Cube) (a b : Sv) : Bool := match c.same sameDepth a b with
  | .ok false => true
  | _ => false

def rests (f : Fairness) (goal : Form Nat) (r : Measure) (s : Sv) (x : Ctx) : Rest → Bool
  | .past t => tells T .steps true x [s] (coreAt 0 goal) t
  | .away t => tells T .hint false x [s] (on r.region 0) t
  | .ready k t ps => tells T .hint true x [s] (readyCore r k) t && match nth f.clauses k with
      | some l => match follow f.table x.cube deep [] budget [s] (.call l.act [.var 0]) ps with
        | some w => differ x.cube s w
        | none => false
      | none => false

def enters (d : Duty) (region : Option Nat) (s : Sv) (x : Ctx) : Opening → Bool
  | .vacuous t => match d.given with
    | some p => tells T .steps false x [s] (coreAt 0 p) t
    | none => false
  | .now t => tells T .steps true x [s] (coreAt 0 d.goal) t
  | .inside t => match region with
    | some n => tells T .hint true x [s] (on n 0) t
    | none => false

def served (c : Context) (a s : Sv) (x : Ctx) : Serve → Bool
  | .same => x.cube.equal a s
  | .path ps => match follow c.base.prog x.cube deep [] budget [a] (.call c.base.next [.var 0]) ps with
    | some w => x.cube.equal w s
    | none => false

/-- Each atom gives a Boolean. -/
def answered (atoms : List Nat) (s : Sv) (x : Ctx) (ts : List Total) : Bool :=
  zipAll (fun a t => t.check T .steps deep none x budget [s] (on a 0)) atoms ts

/-- A check of one state, in cases. -/
def oneGoal {α} (ok : Sv → Ctx → α → Bool) (x : Ctx) (s : Sv) (t : Case α) : Bool := Case.check T (ok s) deep x t
end

theorem oneGoal_sound {T : Tables} {α} {ok : Sv → Ctx → α → Bool} {P : V → Prop}
    (each : ∀ {s x k ρ}, x.Valid T ρ → ok s x k = true → P (s.inst ρ)) : GoalSound T (oneGoal T ok) P :=
  fun _ _ _ _ v h => case_sound (fun _ _ v ok => each v ok) v h

/-- What is known of a step whose reason is accepted. -/
def Reasoned (j : JudgedT) (q : Prog) (goal : Form Nat) (e : Core) (v w : V) : Prop :=
  v = w ∨ At j goal v ∨ At j goal w ∨ eval q budget [v, w] e = .ok (.bool true)

theorem reasons_sound {T : Tables} {j : JudgedT} {q goal e a s x k ρ} (atoms : T .steps = j.table) (hint : T .hint = q)
    (v : x.Valid T ρ) (ok : reasons T goal e a s x k = true) : Reasoned j q goal e (a.inst ρ) (s.inst ρ) := by
  cases k with
  | same => exact .inl (equal_sound v.sat ok)
  | past t => exact .inr (.inl ((core_means (Nat.le_refl _) rfl (atoms ▸ tells_sound (env := [a]) v ok)).mpr rfl))
  | goal t => exact .inr (.inr (.inl ((core_means (Nat.le_refl _) rfl (atoms ▸ tells_sound (env := [s]) v ok)).mpr rfl)))
  | measured t => exact .inr (.inr (.inr (hint ▸ tells_sound (env := [a, s]) v ok)))

theorem differ_sound {c : Cube} {ρ a b} (sat : c.Sat ρ) (h : differ c a b = true) : a.inst ρ ≠ b.inst ρ := by
  unfold differ at h
  have t := same_tells (n := sameDepth) (a := a) (b := b) sat
  split at h
  · rename_i e
    rw [e] at t
    exact fun same => absurd (t.mpr same) (by simp)
  · cases h

/-- What is known of a state whose certificate is accepted. -/
def Rested (j : JudgedT) (q : Prog) (f : Fairness) (goal : Form Nat) (r : Measure) (v : V) : Prop :=
  At j goal v ∨ ¬ r.In q v ∨ ∃ k l, nth f.clauses k = some l ∧ eval q budget [v] (readyCore r k) = .ok (.bool true) ∧
    Gives (run f.table budget [v] (.call l.act [.var 0])) (v ≠ ·)

theorem rests_sound {T : Tables} {j : JudgedT} {q f goal r s x k ρ} (atoms : T .steps = j.table) (hint : T .hint = q)
    (v : x.Valid T ρ) (ok : rests T f goal r s x k = true) : Rested j q f goal r (s.inst ρ) := by
  cases k with
  | past t => exact .inl ((core_means (Nat.le_refl _) rfl (atoms ▸ tells_sound (env := [s]) v ok)).mpr rfl)
  | away t =>
    refine .inr (.inl fun i => ?_)
    have no := on_value (Nat.le_refl _) rfl (hint ▸ tells_sound (env := [s]) v ok)
    cases i.symm.trans no
  | ready k t ps =>
    simp only [rests, Bool.and_eq_true] at ok
    obtain ⟨ready, ok⟩ := ok
    split at ok <;> try contradiction
    rename_i l at_
    split at ok <;> try contradiction
    rename_i w path
    refine .inr (.inr ⟨k, l, at_, hint ▸ tells_sound (env := [s]) v ready, fun ws b ran => ?_⟩)
    obtain ⟨u, m, e⟩ := follow_sound (p := f.table) (env := [s]) v.sat path ws b ran
    exact ⟨u, m, fun same => differ_sound v.sat ok (same.trans e)⟩

def Entered (j : JudgedT) (q : Prog) (d : Duty) (region : Option Nat) (v : V) : Prop :=
  d.Given j v → At j d.goal v ∨ ∃ n, region = some n ∧ value q n v = .ok (.bool true)

theorem enters_sound {T : Tables} {j : JudgedT} {q d region s x k ρ} (atoms : T .steps = j.table) (hint : T .hint = q)
    (v : x.Valid T ρ) (ok : enters T d region s x k = true) : Entered j q d region (s.inst ρ) := by
  intro given
  cases k with
  | vacuous t =>
    simp only [enters] at ok
    split at ok
    · rename_i p e
      have := (core_means (Nat.le_refl _) rfl (atoms ▸ tells_sound (env := [s]) v ok)).mp (given p e)
      cases this
    · cases ok
  | now t => exact .inl ((core_means (Nat.le_refl _) rfl (atoms ▸ tells_sound (env := [s]) v ok)).mpr rfl)
  | inside t =>
    simp only [enters] at ok
    split at ok
    · exact .inr ⟨_, rfl, on_value (Nat.le_refl _) rfl (hint ▸ tells_sound (env := [s]) v ok)⟩
    · cases ok

theorem served_sound {T : Tables} {c : Context} {a s x k ρ} (v : x.Valid T ρ) (ok : served c a s x k = true) :
    a.inst ρ = s.inst ρ ∨
      Gives (run c.base.prog budget [a.inst ρ] (.call c.base.next [.var 0])) (· = s.inst ρ) := by
  cases k with
  | same => exact .inl (equal_sound v.sat ok)
  | path ps =>
    simp only [served] at ok
    split at ok
    · rename_i w path
      refine .inr fun ws b ran => ?_
      obtain ⟨u, m, e⟩ := follow_sound (p := c.base.prog) (env := [a]) v.sat path ws b ran
      exact ⟨u, m, (show u = w.inst ρ from e).trans (equal_sound v.sat ok)⟩
    · cases ok

theorem answered_sound {T : Tables} {j : JudgedT} {atoms s x ts ρ} (linked : T .steps = j.table) (v : x.Valid T ρ)
    (ok : answered T atoms s x ts = true) : ∀ i ∈ atoms, ∃ b, j.truth i (s.inst ρ) = .ok b := by
  intro i m
  obtain ⟨t, h⟩ := zipAll_mem ok i m
  obtain ⟨b, e, _⟩ := total_sound h ρ v
  rw [linked] at e
  exact ⟨b, by simp only [JudgedT.truth, call_at (i := 0) (Nat.le_refl _) rfl e]⟩

/-! ## Tasks -/

/-- An action that is followed from a context, and what is asked of each state that it gives. -/
structure Task (α : Type) where
  tables : Tables
  ctx : Ctx
  fuel : Nat
  env : List Sv
  act : Act
  goal : Ctx → Sv → Case α → Bool

/-- The parts from `p` to `q` of the groups from `a` to `b` are checked, as in `edgeRun`. -/
def taskRun {α} (k : Task α) (t : Track α) (a b p q : Nat) : Bool :=
  check k.tables k.goal (filled k.tables k.goal t.subs a b p q) deep k.ctx [] k.fuel k.env k.act t.run

theorem taskRun_groups {α} {k : Task α} {t a b d p q} (l : taskRun k t a b p q = true) (m : taskRun k t b d p q = true) :
    taskRun k t a d p q = true := check_meet groups_join l m
theorem taskRun_parts {α} {k : Task α} {t a b p q s} (l : taskRun k t a b p q = true) (m : taskRun k t a b q s = true) :
    taskRun k t a b p s = true := check_meet parts_join l m

/-- All of it is checked. -/
def Done {α} (k : Task α) (t : Track α) : Prop := taskRun k t 0 t.subs.length 0 (longest t.subs) = true

theorem done_of {α} {k : Task α} {t n m} (run : taskRun k t 0 n 0 m = true)
    (sizes : (Nat.beq t.subs.length n && Nat.beq (longest t.subs) m) = true) : Done k t := all_of run sizes

theorem done_sound {α} {k : Task α} {t Q ρ} (h : Done k t) (sound : GoalSound k.tables k.goal Q)
    (v : k.ctx.Valid k.tables ρ) : Good (run (k.tables .model) k.fuel (k.env.map (Sv.inst ρ)) k.act) Q :=
  filled_sound sound v h

section
variable (c : Context) (h : Hint) (i : Nat) (f : Fairness) (j : JudgedT)

def answerTask : Task (List Total) :=
  let T := views c.base.prog h j.table
  ⟨T, source c h, budget, [h.shape], .ret (.var 0), oneGoal T (answered T j.form.atoms)⟩

def serveTask (l : Clause) : Task Serve :=
  let T := views f.table h f.table
  ⟨T, source c h, budget + 1, [h.shape], paired l.act, pairGoal T (served c)⟩

/-- The states where a duty begins: those that `init` gives, or all. -/
def entryTask (d : Duty) (region : Option Nat) : Task Opening :=
  let T := views c.base.prog h j.table
  match d.every with
  | true => ⟨T, source c h, budget, [h.shape], .ret (.var 0), oneGoal T (enters T d region)⟩
  | false => ⟨T, nothing, budget, [], .call i [], oneGoal T (enters T d region)⟩

def restTask (goal : Form Nat) (r : Measure) : Task Rest :=
  let T := views c.base.prog h j.table
  ⟨T, source c h, budget, [h.shape], .ret (.var 0), oneGoal T (rests T f goal r)⟩

def nearTask (goal : Form Nat) (r : Measure) : Task Reason :=
  let T := views c.base.prog h j.table
  ⟨T, source c h, budget + 1, [h.shape], paired c.base.next, pairGoal T (reasons T goal (nearCore r))⟩

/-- After reaching the goal, every step must preserve it, including steps outside the fair actions. -/
def preserveCore (goal : Form Nat) : Core := .ite (coreAt 0 goal) (coreAt 1 goal) yes

def preserveTask (goal : Form Nat) : Task Total :=
  let T := views c.base.prog h j.table
  ⟨T, source c h, budget + 1, [h.shape], paired c.base.next,
    pairGoal T fun a s x => tells T .steps true x [a, s] (preserveCore goal)⟩

def fallTask (goal : Form Nat) (r : Measure) (k : Nat) (l : Clause) : Task Reason :=
  let T := views f.table h j.table
  ⟨T, source c h, budget + 1, [h.shape], paired l.act, pairGoal T (reasons T goal (fallCore r k))⟩
end

/-- Each clause runs through, and each change that its action makes is a step of the model. -/
inductive Serves (c : Context) (h : Hint) (f : Fairness) : List Clause → Prop where
  | nil : Serves c h f []
  | cons {l ls} (t : Track Serve) (run : Done (serveTask c h f l) t)
      (rest : Serves c h f ls) : Serves c h f (l :: ls)

/-- The clauses from place `k` on: where one helps, its action reaches the goal or lowers the rank. -/
inductive Falls (c : Context) (h : Hint) (f : Fairness) (j : JudgedT) (goal : Form Nat) (r : Measure) :
    Nat → List Clause → Prop where
  | nil {k} : Falls c h f j goal r k []
  | cons {k l ls} (t : Track Reason) (run : Done (fallTask c h f j goal r k l) t)
      (rest : Falls c h f j goal r (k + 1) ls) : Falls c h f j goal r k (l :: ls)


/-- The duties of a property, one for each part. A part without one leaves the property without a proof. -/
def dutiesOf (p : Form Nat) : Option (List Duty) := allSome dutyOf p.conjuncts

theorem allSome_mem {α β} {f : α → Option β} : ∀ {as bs}, allSome f as = some bs → ∀ a ∈ as, ∃ b ∈ bs, f a = some b
  | [], _, _, _, m => by cases m
  | a :: as, bs, h, x, m => by
    unfold allSome at h
    split at h <;> try contradiction
    rename_i b bs' one more
    cases h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨b, List.mem_cons_self, one⟩
    · obtain ⟨d, m, e⟩ := allSome_mem more x m
      exact ⟨d, List.mem_cons_of_mem _ m, e⟩

/-! ## Soundness -/

/-- What a checked action of a clause says of the fairness. -/
theorem changes_of {f : Fairness} {l : Clause} {v ws}
    (ran : run f.table budget [v] (.call l.act [.var 0]) = .done ws false) :
    f.changes l v = .ok (ws.filter (!v.same ·)) := by
  let q : Program := ⟨.full, f.table, l.act, [], .never, false, false, none, []⟩
  have same : run f.table budget [] (.call l.act [.lit v]) = run f.table budget [v] (.call l.act [.var 0]) :=
    transition_var (p := q)
  simp only [Fairness.changes, same, ran, Run.whole]

theorem takes_of {f : Fairness} {l : Clause} {v w ws}
    (ran : run f.table budget [v] (.call l.act [.var 0]) = .done ws false) : f.Takes l v w ↔ w ∈ ws ∧ v ≠ w := by
  unfold Fairness.Takes
  rw [changes_of ran]
  constructor
  · rintro ⟨_, e, m⟩
    cases e
    obtain ⟨m, other⟩ := List.mem_filter.mp m
    exact ⟨m, fun same => by simp [same_iff.mpr same] at other⟩
  · rintro ⟨m, other⟩
    refine ⟨_, rfl, List.mem_filter.mpr ⟨m, ?_⟩⟩
    cases e : v.same w with
    | false => rfl
    | true => exact absurd (same_iff.mp e) other

theorem free_lets {c : Context} (free : c.constraints = []) {v} : c.lets none v = .ok true := by
  obtain ⟨p, ks⟩ := c
  cases free
  rfl

section
variable {c : Context} {h : Hint} {i : Nat} {f : Fairness} {j : JudgedT}

/-- The invariant of the hint, which the certificates of safety prove. -/
abbrev Inside (c : Context) (h : Hint) (v : V) : Prop := h.Inv (tables c.base.prog h) v

/-- An action that is followed with its source, from a state of the invariant. -/
theorem pair_sound {α} {m s : Prog} {n : Nat} {ok : Sv → Sv → Ctx → α → Bool} {P : V → V → Prop} {t : Track α} {v}
    (hint : hinted c h = true) (inv : Inside c h v)
    (each : ∀ {a s' x k ρ}, x.Valid (views m h s) ρ → ok a s' x k = true → P (a.inst ρ) (s'.inst ρ))
    (h' : Done ⟨views m h s, source c h, budget + 1, [h.shape], paired n, pairGoal (views m h s) ok⟩ t) :
    ∃ ws, run m budget [v] (.call n [.var 0]) = .done ws false ∧ ∀ w ∈ ws, P v w := by
  obtain ⟨ρ, rfl, valid⟩ := inside_valid (m := m) (s := s) hint inv
  obtain ⟨us, ran, all⟩ := done_sound h' (pairGoal_sound (P := P) each) valid
  obtain ⟨ws, alone, rfl⟩ := paired_back (p := m) ran
  refine ⟨ws, alone, fun w m => ?_⟩
  obtain ⟨_, a, b, e, p⟩ := all _ (List.mem_map_of_mem m)
  cases e
  exact p

theorem one_sound {α} {m s : Prog} {ok : Sv → Ctx → α → Bool} {P : V → Prop} {t : Track α} {v}
    (hint : hinted c h = true) (inv : Inside c h v)
    (each : ∀ {s' x k ρ}, x.Valid (views m h s) ρ → ok s' x k = true → P (s'.inst ρ))
    (h' : Done ⟨views m h s, source c h, budget, [h.shape], .ret (.var 0), oneGoal (views m h s) ok⟩ t) : P v := by
  obtain ⟨ρ, rfl, valid⟩ := inside_valid (m := m) (s := s) hint inv
  obtain ⟨us, ran, all⟩ := done_sound h' (oneGoal_sound (P := P) each) valid
  have one : run m budget [h.shape.inst ρ] (.ret (.var 0)) = .done [h.shape.inst ρ] false := by
    rw [show budget = budget - 2 + 2 from rfl]
    rfl
  cases one.symm.trans ran
  exact all _ List.mem_cons_self

theorem serves_sound (hint : hinted c h = true) {v} (inv : Inside c h v) : ∀ {ls}, Serves c h f ls → ∀ l ∈ ls,
    ∃ ws, run f.table budget [v] (.call l.act [.var 0]) = .done ws false ∧
      ∀ w ∈ ws, v = w ∨ Gives (run c.base.prog budget [v] (.call c.base.next [.var 0])) (· = w)
  | _, .nil, _, m => by cases m
  | _, .cons _ run rest, l, m => by
    rcases List.mem_cons.mp m with rfl | m
    · exact pair_sound hint inv (P := fun v w => v = w ∨ Gives (F0.V11.run c.base.prog budget [v]
        (.call c.base.next [.var 0])) (· = w)) served_sound run
    · exact serves_sound hint inv rest l m

theorem falls_sound {goal r} (hint : hinted c h = true) {v} (inv : Inside c h v) : ∀ {ls k},
    Falls c h f j goal r k ls → ∀ n l, nth ls n = some l → ∃ ws,
      run f.table budget [v] (.call l.act [.var 0]) = .done ws false ∧
        ∀ w ∈ ws, Reasoned j h.q goal (fallCore r (k + n)) v w
  | _, _, .nil, _, _, e => by cases e
  | _, _, .cons _ run _, 0, _, e => by
    cases e
    exact pair_sound hint inv (reasons_sound rfl rfl) run
  | _, k, .cons _ _ rest, n + 1, l, e => by
    have := falls_sound hint inv rest n l e
    rwa [show k + 1 + n = k + (n + 1) by omega] at this

/-- What the certificates of safety show of a model without constraints: from a state of the invariant the step runs
through, no state fails, and the steps stay in the invariant. -/
def Steps (c : Context) (h : Hint) : Prop :=
  ∀ v, Inside c h v → ∃ ws, c.base.look v = .ok (ws, none) ∧ ∀ w ∈ ws, Inside c h w

theorem Steps.closed (s : Steps c h) {v} (inv : Inside c h v) : ∀ w ∈ c.base.edges v, Inside c h w := by
  obtain ⟨ws, look, each⟩ := s v inv
  intro w m
  unfold Program.edges at m
  rw [look] at m
  exact each w (mem_dedup.mp m)

/-- The steps that the behaviors of the model have are the states that `next` gives. -/
theorem steps_of {v ws} (steps : Steps c h) (inv : Inside c h v)
    (ran : run c.base.prog budget [v] (.call c.base.next [.var 0]) = .done ws false) {w} :
    w ∈ c.base.edges v ↔ w ∈ ws := by
  obtain ⟨us, look, _⟩ := steps v inv
  cases (transition_var.trans ran).symm.trans (look_clean look)
  unfold Program.edges
  rw [look]
  exact mem_dedup

/-- **A checked measure is a proof**: from a state of the region a fair run reaches the goal. -/
theorem measured {goal : Form Nat} {r : Measure} {u : Track Rest} {n : Track Reason} (hint : hinted c h = true)
    (steps : Steps c h) (rest : Done (restTask c h f j goal r) u) (near : Done (nearTask c h j goal r) n)
    (falls : Falls c h f j goal r 0 f.clauses) :
    Helped c.base f (fun v => Inside c h v ∧ r.In h.q v) (At j goal) (fun v => natOf (value h.q r.rank v))
      fun v => (nth f.clauses (natOf (value h.q r.helper v))).getD ⟨false, 0⟩ := by
  have ready : ∀ v, Inside c h v → r.In h.q v → ¬ At j goal v → ∃ k l z, nth f.clauses k = some l ∧
      value h.q r.helper v = .ok (.int k) ∧ value h.q r.rank v = .ok (.int z) ∧ 0 ≤ z ∧
        Gives (run f.table budget [v] (.call l.act [.var 0])) (v ≠ ·) := by
    intro v inv i no
    rcases one_sound hint inv (rests_sound (j := j) rfl rfl) rest with goal | out | ⟨k, l, at_, ok, moves⟩
    · exact absurd goal no
    · exact absurd i out
    · obtain ⟨⟨z, ez, le⟩, ek⟩ := ready_means ok i
      exact ⟨k, l, z, at_, ek, ez, le, moves⟩
  -- A lower rank is lower as a natural number, since the rank after the step is no less than 0 either.
  have lower : ∀ v w, Inside c h w → r.In h.q w → ¬ At j goal w → Lower h.q r v w →
      natOf (value h.q r.rank w) < natOf (value h.q r.rank v) := by
    rintro v w inv i no ⟨x, y, ex, ey, lt⟩
    obtain ⟨_, _, z, _, _, ez, le, _⟩ := ready w inv i no
    cases ey.symm.trans ez
    rw [ex, ey]
    simp only [natOf]
    omega
  have stays : ∀ v, Inside c h v → r.In h.q v → ¬ At j goal v → ∀ w ∈ c.base.edges v, At j goal w ∨
      (r.In h.q w ∧ (Lower h.q r v w ∨
        (value h.q r.rank w = value h.q r.rank v ∧ value h.q r.helper w = value h.q r.helper v))) := by
    intro v inv i no w m
    obtain ⟨ws, ran, each⟩ := pair_sound hint inv (reasons_sound (j := j) rfl rfl) near
    rcases each w ((steps_of steps inv ran).mp m) with rfl | past | goal | ok
    · exact .inr ⟨i, .inr ⟨rfl, rfl⟩⟩
    · exact absurd past no
    · exact .inl goal
    · exact .inr (near_means ok i)
  refine ⟨fun v ⟨inv, i⟩ no => ?_, fun v ⟨inv, i⟩ no => ?_, fun v ⟨inv, i⟩ no w m => ?_, fun v ⟨inv, i⟩ no w m takes => ?_⟩
  · obtain ⟨k, l, _, at_, ek, _⟩ := ready v inv i no
    simp only [ek, natOf, Int.toNat_natCast, at_, Option.getD_some]
    exact nth_mem at_
  · obtain ⟨k, l, _, at_, ek, _, _, moves⟩ := ready v inv i no
    simp only [ek, natOf, Int.toNat_natCast, at_, Option.getD_some]
    obtain ⟨ws, ran, _⟩ := falls_sound hint inv falls k l at_
    obtain ⟨w, m, other⟩ := moves ws false ran
    obtain ⟨us, e, m⟩ := (takes_of ran).mpr ⟨m, other⟩
    cases us with
    | nil => cases m
    | cons u us => exact ⟨u, us, e⟩
  · by_cases goal : At j goal w
    · exact .inl goal
    · obtain ⟨i', less | ⟨er, eh⟩⟩ := (stays v inv i no w m).resolve_left goal
      · exact .inr ⟨⟨steps.closed inv w m, i'⟩, .inl (lower v w (steps.closed inv w m) i' goal less)⟩
      · exact .inr ⟨⟨steps.closed inv w m, i'⟩, .inr ⟨by rw [er], by rw [eh]⟩⟩
  · by_cases goal : At j goal w
    · exact .inl goal
    · obtain ⟨k, l, _, at_, ek, _⟩ := ready v inv i no
      simp only [ek, natOf, Int.toNat_natCast, at_, Option.getD_some] at takes
      obtain ⟨ws, ran, each⟩ := falls_sound hint inv falls k l at_
      obtain ⟨m', other⟩ := (takes_of ran).mp takes
      rw [Nat.zero_add] at each
      rcases each w m' with same | past | goal' | ok
      · exact absurd same other
      · exact absurd past no
      · exact absurd goal' goal
      · exact .inr (lower v w (steps.closed inv w m) ((stays v inv i no w m).resolve_left goal).1 goal
          (fall_means ok i ek))

/-- A state where a duty begins is one that the certificate is about. -/
theorem entry_sound {d : Duty} {region t raw} (hint : hinted c h = true)
    (ran : Loads.initial c.base.prog i = .done raw false) (entry : Done (entryTask c h i j d region) t) {v}
    (inv : Inside c h v) (from_ : d.every = true ∨ v ∈ raw) : Entered j h.q d region v := by
  unfold entryTask at entry
  cases every : d.every with
  | true =>
    simp only [every] at entry
    exact one_sound hint inv (enters_sound rfl rfl) entry
  | false =>
    simp only [every] at entry
    have m := from_.resolve_left (by simp [every])
    obtain ⟨ws, ran', all⟩ := done_sound entry (oneGoal_sound (P := Entered j h.q d region) (enters_sound rfl rfl))
      (nothing_valid (ρ := fun _ => .bool false))
    change run c.base.prog budget [] (.call i []) = _ at ran'
    change run c.base.prog budget [] (.call i []) = _ at ran
    cases ran.symm.trans ran'
    exact all v m

def Retained (c : Context) (h : Hint) (j : JudgedT) (d : Duty) : Prop :=
  d.persistent = false ∨ ∃ t, Done (preserveTask c h j d.goal) t

private theorem preserves {T : Tables} {goal a s x t ρ} (atoms : T .steps = j.table) (valid : x.Valid T ρ)
    (ok : tells T .steps true x [a, s] (preserveCore goal) t = true) :
    At j goal (a.inst ρ) → At j goal (s.inst ρ) := by
  intro before
  have checked := tells_sound valid ok
  rw [atoms] at checked
  rcases ite_ok (n := budget - 1) checked with ⟨_, after⟩ | ⟨off, _⟩
  · exact (core_means (i := 1) (by decide) rfl after).mpr rfl
  · cases (core_means (i := 0) (by decide) rfl off).mp before

private theorem reachedGoal {d : Duty} {σ : Nat → V} {n} (hint : hinted c h = true) (steps : Steps c h)
    (inside : ∀ n, Inside c h (σ n)) (runs : c.base.Runs σ) (keep : Retained c h j d)
    (goal : At j d.goal (σ n)) : d.ReachedGoal j σ n := by
  refine ⟨goal, fun persistent m le => ?_⟩
  obtain ⟨t, proof⟩ := keep.resolve_left (by simp [persistent])
  induction le with
  | refl => exact goal
  | @step m _ ih =>
    rcases runs m with same | edge
    · rw [same]; exact ih
    obtain ⟨ws, ran, each⟩ := pair_sound (P := fun a b => At j d.goal a → At j d.goal b)
      hint (inside m) (preserves (j := j) rfl) proof
    exact each _ ((steps_of steps (inside m) ran).mp edge) ih

inductive DutyCheck (c : Context) (h : Hint) (i : Nat) (f : Fairness) (j : JudgedT) (d : Duty) : Prop where
  | now (keep : Retained c h j d) (t : Track Opening) (entry : Done (entryTask c h i j d none) t)
  | window (keep : Retained c h j d) (later : d.later = true) (k l : Clause)
      (rule : Window f k l (h.Inv (tables c.base.prog h)) (At j d.goal))
  | later (keep : Retained c h j d) (later : d.later = true) (r : Measure) (t : Track Opening) (u : Track Rest) (n : Track Reason)
      (entry : Done (entryTask c h i j d (some r.region)) t) (rest : Done (restTask c h f j d.goal r) u)
      (near : Done (nearTask c h j d.goal r) n) (falls : Falls c h f j d.goal r 0 f.clauses)
  | kept (first : d.every = false) (now : d.later = false) (R : V → Prop)
      (start : ∀ raw, Loads.initial c.base.prog i = .done raw false → ∀ v ∈ raw, d.Given j v → R v)
      (stay : Steps c h → ∀ v, Inside c h v → R v → ∀ w ∈ c.base.edges v, R w)
      (goal : ∀ v, R v → At j d.goal v)

/-- **Soundness of the check.** The property holds of the model with the starts that `init` gives, in the sense of
`TemporalContext.Holds`: no atom and no action faults, a fair behavior goes on from every reachable state, and every
fair behavior satisfies the formula. -/
theorem holds_of {raw} {ts : Track (List Total)} (hint : hinted c h = true)
    (ran : Loads.initial c.base.prog i = .done raw false)
    (steps : Steps c h) (inside : ∀ v, (Loads.startAt c raw).Within v → Inside c h v)
    (serve : Serves c h f f.clauses) (answer : Done (answerTask c h j) ts)
    {ds} (all : dutiesOf j.form = some ds) (duties : ∀ d ∈ ds, DutyCheck c h i f j d) :
    Holds (Loads.startAt c raw).base f j := by
  have free : c.constraints = [] := by
    simp only [hinted, Bool.and_eq_true] at hint
    exact List.isEmpty_iff.mp hint.1
  have reached : ∀ v, Reached (Loads.startAt c raw).base v → Inside c h v := fun v r =>
    inside v (within_reached (c := Loads.startAt c raw) free r)
  have fair : ∀ v, Inside c h v → ∀ l ∈ f.clauses, ∃ ws, f.changes l v = .ok ws := fun v inv l m =>
    let ⟨_, ran, _⟩ := serves_sound hint inv serve l m
    ⟨_, changes_of ran⟩
  refine ⟨fun v r => one_sound hint (reached v r) (P := fun v => ∀ i ∈ j.form.atoms, ∃ b, j.truth i v = .ok b)
    (answered_sound rfl) answer, fun v r => fair v (reached v r), fun v r => ?_, fun σ behaves fairly => ?_⟩
  · refine serves (I := Inside c h) fair
      (fun v inv l m w takes => ?_) (fun v inv => steps.closed inv) (reached v r)
    obtain ⟨ws, ran, each⟩ := serves_sound hint inv serve l m
    obtain ⟨m', other⟩ := (takes_of ran).mp takes
    have path := (each w m').resolve_left other
    obtain ⟨us, look, _⟩ := steps v inv
    have next := transition_var.symm.trans (look_clean look)
    obtain ⟨u, mu, rfl⟩ := path us false next
    exact (steps_of steps inv next).mpr mu
  · have at_ := behaves_reached behaves
    rw [JudgedT.Sat, Form.sat_conjuncts]
    intro p m
    obtain ⟨d, m, is⟩ := allSome_mem all p m
    have check := duties d m
    refine duty_sat is fun n begins given => ?_
    have inv := reached _ (at_ n)
    have from_ : d.every = true ∨ σ n ∈ raw := begins.imp id fun zero => by
      subst zero
      exact mem_compact.mp behaves.1
    have arrived := fun {k} => reachedGoal (j := j) (d := d) (n := k) (σ := σ) hint steps
      (fun m => reached _ (at_ m)) behaves.2
    cases check with
    | window keep later _ _ rule =>
      obtain ⟨k, le, goal⟩ := rule.eventually (fun m => reached _ (at_ m)) fairly n
      exact .inr ⟨later, k, le, arrived keep goal⟩
    | now keep t entry =>
      rcases entry_sound hint ran entry inv from_ given with goal | ⟨_, none_, _⟩
      · by_cases later : d.later = true
        · exact .inr ⟨later, n, Nat.le_refl _, arrived keep goal⟩
        · exact .inl ⟨by simpa using later, arrived keep goal⟩
      · cases none_
    | kept first now R start stay goal =>
      have zero := begins.resolve_left (by simp [first])
      subst n
      have all : ∀ m, R (σ m) := by
        intro m
        induction m with
        | zero => exact start raw ran _ (mem_compact.mp behaves.1) given
        | succ m ih =>
          rcases behaves.2 m with same | edge
          · rw [same]; exact ih
          · exact stay steps _ (reached _ (at_ m)) ih _ edge
      exact .inl ⟨now, goal _ (all 0), fun _ m _ => goal _ (all m)⟩
    | later keep later r t u near entry rest near' falls =>
      refine .inr ⟨later, ?_⟩
      rcases entry_sound hint ran entry inv from_ given with goal | ⟨_, some_, region⟩
      · exact ⟨n, Nat.le_refl _, arrived keep goal⟩
      · cases some_
        obtain ⟨k, le, goal⟩ := (measured hint steps rest near' falls).eventually behaves.2 fairly (n := n) ⟨inv, region⟩
        exact ⟨k, le, arrived keep goal⟩
end

end F0.V11.Progress
