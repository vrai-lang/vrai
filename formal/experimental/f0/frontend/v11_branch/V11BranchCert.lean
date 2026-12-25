import V11Branch
import V11PastCert

/-!
# Certificates for properties of branching time

A certificate has a number for some of the states, once for each operator of the formula (`Marks`). A state with a number
is one where the operator reaches its goal, and one without is one where it does not:

- for `possibly` and `always_branch`, the goal is at the state or a step goes to a smaller number. Without a number the goal
  is not there, and no step goes to a state that has one;
- for `inevitably` and `potentially_always`, the goal is at the state, or some step changes the state and each that does
  goes to a smaller number. Without a number the goal is not there, and the state is a dead end or some step goes to
  another state without one.

So one certificate decides the formula at every state, whether it is true or false there. The kernel checks each entry
against the steps that it computes itself (`Branch.fits`), and `Branch.value_iff` says that what it then reads is `Branch.At`.
A property that fails is shown at a start, by a path or by a run, as in `Failing`.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)
open SourceSem (Res)

/-- The numbers of a certificate, in the shape of the formula. -/
inductive Marks where
  | leaf
  /-- For a formula with two sides. -/
  | two (l r : Marks)
  /-- For an operator, with what its own formula needs. -/
  | ranked (r : Map Nat) (below : Marks)

/-! ## The two ways to reach a goal -/

/-- A state with a number below `n`. -/
def under (r : Map Nat) (n : Nat) (w : V) : Bool := match r.find w with | some k => Nat.blt k n | none => false

/-- The number at `v` is right for a goal that some path reaches. -/
def nears (steps : V → List V) (r : Map Nat) (Q : V → Bool) (v : V) : Bool :=
  match r.find v with
  | some n => Q v || (steps v).any (under r n)
  | none => !Q v && (steps v).all fun w => (r.find w).isNone

/-- The number at `v` is right for a goal that every run reaches. -/
def forces (steps : V → List V) (r : Map Nat) (Q : V → Bool) (v : V) : Bool :=
  match r.find v with
  | some n => Q v || (!(steps v).all (·.same v) && (steps v).all fun w => w.same v || under r n w)
  | none => !Q v && ((steps v).all (·.same v) || (steps v).any fun w => !w.same v && (r.find w).isNone)

section Goals
variable {p : Program} {r : Map Nat} {Q : V → Bool} {I : V → Prop} (closed : ∀ v, I v → ∀ w ∈ p.edges v, I w)
include closed

theorem nears_some (h : ∀ v, I v → nears (legal.steps p) r Q v = true) :
    ∀ b n v, n ≤ b → I v → r.find v = some n → ∃ w, Reaches p v w ∧ I w ∧ Q w = true := by
  intro b
  induction b with
  | zero =>
    intro n v le hv found
    have e := h v hv
    rw [nears, found] at e
    rcases Bool.or_eq_true _ _ |>.mp e with goal | step
    · exact ⟨v, .here v, hv, goal⟩
    · obtain ⟨w, _, less⟩ := List.any_eq_true.mp step
      unfold under at less
      split at less
      · have := Nat.blt_eq.mp less
        omega
      · cases less
  | succ b ih =>
    intro n v le hv found
    have e := h v hv
    rw [nears, found] at e
    rcases Bool.or_eq_true _ _ |>.mp e with goal | step
    · exact ⟨v, .here v, hv, goal⟩
    · obtain ⟨w, hw, less⟩ := List.any_eq_true.mp step
      have step := mem_steps_iff.mp hw
      unfold under at less
      split at less
      · rename_i k found'
        have := Nat.blt_eq.mp less
        obtain ⟨x, path, hx, goal⟩ := ih k w (by omega) (closed v hv w step) found'
        exact ⟨x, .step step path, hx, goal⟩
      · cases less

theorem nears_none (h : ∀ v, I v → nears (legal.steps p) r Q v = true) {v w} (path : Reaches p v w) (hv : I v)
    (found : r.find v = none) : Q w = false := by
  induction path with
  | here v =>
    have e := h v hv
    rw [nears, found] at e
    simpa using (Bool.and_eq_true _ _ |>.mp e).1
  | step step _ ih =>
    have e := h _ hv
    rw [nears, found] at e
    have := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp e).2 _ (mem_steps_iff.mpr step)
    exact ih (closed _ hv _ step) (Option.isNone_iff_eq_none.mp this)

/-- **A state has a number exactly if a goal can be reached from it.** -/
theorem nears_iff (h : ∀ v, I v → nears (legal.steps p) r Q v = true) {v} (hv : I v) :
    (r.find v).isSome = true ↔ ∃ w, Reaches p v w ∧ Q w = true := by
  constructor
  · intro some_
    obtain ⟨n, found⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨w, path, _, goal⟩ := nears_some closed h n n v (Nat.le_refl n) hv found
    exact ⟨w, path, goal⟩
  · rintro ⟨w, path, goal⟩
    cases found : r.find v with
    | some n => rfl
    | none => rw [nears_none closed h path hv found] at goal; cases goal

theorem forces_some (h : ∀ v, I v → forces (legal.steps p) r Q v = true) :
    ∀ b n v σ, n ≤ b → I v → r.find v = some n → p.Onward v σ → ∃ i, Q (σ i) = true := by
  intro b
  induction b with
  | zero =>
    intro n v σ le hv found go
    have e := h v hv
    rw [forces, found] at e
    simp only [Bool.or_eq_true, Bool.and_eq_true] at e
    rcases e with goal | ⟨some_, each⟩
    · exact ⟨0, go.from_ ▸ goal⟩
    · refine (Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp some_) (List.all_eq_true.mpr fun w hw => ?_)).elim
      rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp each w hw) with s | s
      · exact s
      · unfold under at s
        split at s
        · have := Nat.blt_eq.mp s
          omega
        · cases s
  | succ b ih =>
    intro n v σ le hv found go
    have e := h v hv
    rw [forces, found] at e
    simp only [Bool.or_eq_true, Bool.and_eq_true] at e
    rcases e with goal | ⟨some_, each⟩
    · exact ⟨0, go.from_ ▸ goal⟩
    · have moves : ¬ ∀ w ∈ p.edges (σ 0), w = σ 0 := fun none =>
        Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp some_) (List.all_eq_true.mpr fun w hw =>
          same_iff.mpr (go.from_ ▸ none w (go.from_.symm ▸ mem_steps_iff.mp hw)))
      obtain ⟨i, stays, leaves⟩ := go.goes.leaves moves
      have here := stays i (Nat.le_refl _)
      simp only [Nat.zero_add] at here leaves
      have step : σ (i + 1) ∈ p.edges v := by
        rcases go.runs i with same | step
        · exact (leaves (same.trans here)).elim
        · rw [here, go.from_] at step
          exact step
      have s := List.all_eq_true.mp each _ (mem_steps_iff.mpr step)
      rw [Bool.or_eq_true, same_iff] at s
      rcases s with s | s
      · exact (leaves (s.trans go.from_.symm)).elim
      · unfold under at s
        split at s
        · rename_i k found'
          have := Nat.blt_eq.mp s
          obtain ⟨j, goal⟩ := ih k _ _ (by omega) (closed v hv _ step) found' (go.drop (i + 1))
          exact ⟨_, goal⟩
        · cases s

theorem forces_none (h : ∀ v, I v → forces (legal.steps p) r Q v = true) {v} (hv : I v) (found : r.find v = none) :
    ∃ σ, p.Onward v σ ∧ ∀ n, I (σ n) ∧ Q (σ n) = false := by
  obtain ⟨σ, go, all⟩ := p.stays (fun v => I v ∧ r.find v = none) (fun v hv => by
    have e := h v hv.1
    rw [forces, hv.2] at e
    simp only [Bool.and_eq_true, Bool.or_eq_true] at e
    rcases e.2 with dead | next
    · exact .inl fun w hw => same_iff.mp (List.all_eq_true.mp dead w (mem_steps_iff.mpr hw))
    · obtain ⟨w, hw, s⟩ := List.any_eq_true.mp next
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at s
      have step := mem_steps_iff.mp hw
      exact .inr ⟨w, step, fun e => by simp [e, same_self] at s, closed v hv.1 w step,
        Option.isNone_iff_eq_none.mp s.2⟩) ⟨hv, found⟩
  refine ⟨σ, go, fun n => ⟨(all n).1, ?_⟩⟩
  have e := h _ (all n).1
  rw [forces, (all n).2] at e
  simpa using (Bool.and_eq_true _ _ |>.mp e).1

/-- **A state has a number exactly if every run from it reaches a goal.** -/
theorem forces_iff (h : ∀ v, I v → forces (legal.steps p) r Q v = true) {v} (hv : I v) :
    (r.find v).isSome = true ↔ ∀ σ, p.Onward v σ → ∃ n, Q (σ n) = true := by
  constructor
  · intro some_ σ go
    obtain ⟨n, found⟩ := Option.isSome_iff_exists.mp some_
    exact forces_some closed h n n v σ (Nat.le_refl n) hv found go
  · intro all
    cases found : r.find v with
    | some n => rfl
    | none =>
      obtain ⟨σ, go, never⟩ := forces_none closed h hv found
      obtain ⟨n, goal⟩ := all σ go
      rw [(never n).2] at goal
      cases goal

end Goals

/-! ## The value of a formula at a state -/

/-- What the certificate says of the formula at `v`. -/
def Branch.value (steps : V → List V) (A : Nat → V → Bool) : Branch Nat → Marks → V → Bool
  | .atom i, _, v => A i v
  | .not f, m, v => !f.value steps A m v
  | .and f g, .two l r, v => f.value steps A l v && g.value steps A r v
  | .or f g, .two l r, v => f.value steps A l v || g.value steps A r v
  | .implies f g, .two l r, v => !f.value steps A l v || g.value steps A r v
  | .possibly _, .ranked r _, v | .inevitably _, .ranked r _, v => (r.find v).isSome
  | .alwaysBranch _, .ranked r _, v | .potentiallyAlways _, .ranked r _, v => !(r.find v).isSome
  | .possiblyNext f, m, v => (steps v).any fun w => !w.same v && f.value steps A m w
  | _, _, _ => false

/-- Is the certificate one for the formula, with every number of it right? `always_branch(f)` fails where a state without
`f` can be reached, and `potentially_always(f)` where every run reaches one. -/
def Branch.fits (steps : V → List V) (A : Nat → V → Bool) (all : Tree) : Branch Nat → Marks → Bool
  | .atom _, _ => true
  | .not f, m | .possiblyNext f, m => f.fits steps A all m
  | .and f g, .two l r | .or f g, .two l r | .implies f g, .two l r => f.fits steps A all l && g.fits steps A all r
  | .possibly f, .ranked r m => f.fits steps A all m && all.every (nears steps r (f.value steps A m))
  | .alwaysBranch f, .ranked r m => f.fits steps A all m && all.every (nears steps r fun v => !f.value steps A m v)
  | .inevitably f, .ranked r m => f.fits steps A all m && all.every (forces steps r (f.value steps A m))
  | .potentiallyAlways f, .ranked r m => f.fits steps A all m && all.every (forces steps r fun v => !f.value steps A m v)
  | _, _ => false

theorem Reaches.within {p : Program} {I : V → Prop} (closed : ∀ v, I v → ∀ w ∈ p.edges v, I w) {v w}
    (h : Reaches p v w) (hv : I v) : I w := by
  induction h with
  | here => exact hv
  | step step _ ih => exact ih (closed _ hv _ step)

/-- **What a right certificate says is so**, at every state of a set that no step leaves. -/
theorem Branch.value_iff {p : Program} {A : Nat → V → Bool} {P : Nat → V → Prop} (same : ∀ i v, A i v = true ↔ P i v)
    {all : Tree} {I : V → Prop} (closed : ∀ v, I v → ∀ w ∈ p.edges v, I w) (known : ∀ v, I v → all.Mem v) :
    ∀ (f : Branch Nat) (m : Marks), f.fits (legal.steps p) A all m = true → ∀ v, I v →
      (f.value (legal.steps p) A m v = true ↔ f.At p P v)
  | .atom i, _, _, v, _ => same i v
  | .not f, m, h, v, hv => by
    rw [Branch.value, Bool.not_eq_true', ← Bool.not_eq_true, value_iff same closed known f m h v hv, Branch.At]
  | .and f g, .two l r, h, v, hv => by
    simp only [Branch.fits, Bool.and_eq_true] at h
    rw [Branch.value, Bool.and_eq_true, value_iff same closed known f l h.1 v hv, value_iff same closed known g r h.2 v hv,
      Branch.At]
  | .or f g, .two l r, h, v, hv => by
    simp only [Branch.fits, Bool.and_eq_true] at h
    rw [Branch.value, Bool.or_eq_true, value_iff same closed known f l h.1 v hv, value_iff same closed known g r h.2 v hv,
      Branch.At]
  | .implies f g, .two l r, h, v, hv => by
    simp only [Branch.fits, Bool.and_eq_true] at h
    rw [Branch.value, Branch.At, ← value_iff same closed known f l h.1 v hv, ← value_iff same closed known g r h.2 v hv]
    cases f.value (legal.steps p) A l v <;> simp
  | .possibly f, .ranked r m, h, v, hv => by
    simp only [Branch.fits, Bool.and_eq_true] at h
    rw [Branch.value, nears_iff closed (fun v hv => Tree.every_mem h.2 (known v hv)) hv, Branch.possibly_iff]
    exact exists_congr fun w => and_congr_right fun path => value_iff same closed known f m h.1 w (path.within closed hv)
  | .alwaysBranch f, .ranked r m, h, v, hv => by
    simp only [Branch.fits, Bool.and_eq_true] at h
    rw [Branch.value, Bool.not_eq_true', ← Bool.not_eq_true,
      nears_iff closed (fun v hv => Tree.every_mem h.2 (known v hv)) hv, Branch.alwaysBranch_iff, not_exists]
    refine forall_congr' fun w => ?_
    rw [not_and]
    refine forall_congr' fun path => ?_
    rw [← value_iff same closed known f m h.1 w (path.within closed hv), Bool.not_eq_true', Bool.not_eq_false]
  | .inevitably f, .ranked r m, h, v, hv => by
    simp only [Branch.fits, Bool.and_eq_true] at h
    rw [Branch.value, forces_iff closed (fun v hv => Tree.every_mem h.2 (known v hv)) hv, Branch.At]
    exact forall_congr' fun σ => forall_congr' fun go => exists_congr fun n =>
      value_iff same closed known f m h.1 _ ((go.reaches n).within closed hv)
  | .potentiallyAlways f, .ranked r m, h, v, hv => by
    simp only [Branch.fits, Bool.and_eq_true] at h
    rw [Branch.value, Bool.not_eq_true', ← Bool.not_eq_true,
      forces_iff closed (fun v hv => Tree.every_mem h.2 (known v hv)) hv, Branch.potentiallyAlways_iff]
    refine not_congr (forall_congr' fun σ => forall_congr' fun go => exists_congr fun n => ?_)
    rw [Bool.not_eq_true', ← Bool.not_eq_true, value_iff same closed known f m h.1 _ ((go.reaches n).within closed hv)]
    rfl
  | .possiblyNext f, m, h, v, hv => by
    rw [Branch.value, List.any_eq_true, Branch.At]
    refine exists_congr fun w => ?_
    rw [mem_steps_iff]
    refine and_congr_right fun step => ?_
    rw [Bool.and_eq_true, value_iff same closed known f m h w (closed v hv w step), Bool.not_eq_true', ← Bool.not_eq_true,
      same_iff]
  | .and _ _, .leaf, h, _, _ | .and _ _, .ranked _ _, h, _, _ | .or _ _, .leaf, h, _, _ | .or _ _, .ranked _ _, h, _, _
  | .implies _ _, .leaf, h, _, _ | .implies _ _, .ranked _ _, h, _, _ | .possibly _, .leaf, h, _, _
  | .possibly _, .two _ _, h, _, _ | .alwaysBranch _, .leaf, h, _, _ | .alwaysBranch _, .two _ _, h, _, _
  | .inevitably _, .leaf, h, _, _ | .inevitably _, .two _ _, h, _, _ | .potentiallyAlways _, .leaf, h, _, _
  | .potentiallyAlways _, .two _ _, h, _, _ => by cases h

/-! ## A property that holds -/

def JudgedB.reads (j : JudgedB) (i : Nat) (v : V) : Bool :=
  match j.truth i v with | .ok b => b | _ => false

theorem JudgedB.reads_iff {j : JudgedB} {i v} : j.reads i v = true ↔ j.Says i v := by
  unfold JudgedB.reads JudgedB.Says
  split
  · rename_i b e
    rw [e]
    simp
  · rename_i no
    simp only [Bool.false_eq_true, false_iff]
    exact no true

/-- Every atom has a meaning at `v`. -/
def JudgedB.answered (j : JudgedB) (v : V) : Bool := j.form.atoms.all fun i => isOk (j.truth i v)

theorem JudgedB.answered_iff {j : JudgedB} {v} : j.answered v = true ↔ j.Answers v := by
  simp only [JudgedB.answered, List.all_eq_true, isOk_iff, JudgedB.Answers]

/-- Every predicate has a value at every state, and the certificate is right. -/
def BranchContext.decided (c : BranchContext) (j : JudgedB) (all : Tree) (m : Marks) : Bool :=
  all.every j.answered && j.form.fits (legal.steps c.base) j.reads all m

def JudgedB.value (j : JudgedB) (c : BranchContext) (m : Marks) (v : V) : Bool :=
  j.form.value (legal.steps c.base) j.reads m v

/-- The property at a place that is judged here. -/
def BranchContext.at_ (c : BranchContext) (k : Occurrence) : Option JudgedB := c.judged.find? fun j => decide (j.at_ = k)

theorem BranchContext.at_some {c : BranchContext} {k j} (h : c.at_ k = some j) : j ∈ c.judged ∧ j.at_ = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

def provesB (c : BranchContext) (k : Occurrence) (all : Tree) (m : Marks) : Bool :=
  match c.at_ k with
  | none => false
  | some j => c.decided j all m && c.base.starts.all (j.value c m)

/-- **One more property holds**, for any proof that `all` has every reachable state. Start with `safeB_nil` and what
`SafeP` says of the model. -/
theorem holdsB_in {g m scope c ks ps bs k all x} (bound : BoundB g m scope c) (older : SafeB g m scope ks ps bs)
    (reached : ∀ v, Reached c.base v → all.Mem v) (h : provesB c k all x = true) : SafeB g m scope ks ps (k :: bs) := by
  obtain ⟨d, b, safe, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · unfold provesB at h
    split at h
    · cases h
    · rename_i j e
      obtain ⟨mem, place⟩ := BranchContext.at_some e
      simp only [BranchContext.decided, Bool.and_eq_true] at h
      exact ⟨j, mem, place, fun v r => JudgedB.answered_iff.mp (Tree.every_mem h.1.1 (reached v r)), fun v start =>
        (Branch.value_iff (fun _ _ => JudgedB.reads_iff) (fun _ r _ step => .step r step) reached _ _ h.1.2 v
          (.start start)).mp (List.all_eq_true.mp h.2 v start)⟩
  · exact holds i mem

/-- The same for a search tree with every start and every step. -/
theorem holdsB {g m scope c ks ps bs k all x} (bound : BoundB g m scope c) (older : SafeB g m scope ks ps bs)
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (h : provesB c k all x = true) :
    SafeB g m scope ks ps (k :: bs) :=
  holdsB_in bound older (reached_mem starts body) h

/-! ## A property that fails -/

/-- Does this show that the formula fails? What it says of the states is read from the certificate. -/
def BranchContext.shown (c : BranchContext) (j : JudgedB) (m : Marks) : Failing → Bool
  | .start v => mem v c.base.starts && !j.value c m v
  | .path tr => match j.form, m, tr with
    | .alwaysBranch f, .ranked _ m, v :: rest =>
      legal c.base (v :: rest) && !f.value (legal.steps c.base) j.reads m v
    | _, _, _ => false
  | .run l => match j.form, m with
    | .inevitably f, .ranked _ m =>
      mem (l.run 0) c.base.starts && (l.steps.states.all fun e => c.base.goes e.1 e.2) && goesOn c.base l &&
        l.states.all fun v => !f.value (legal.steps c.base) j.reads m v
    | _, _ => false

theorem Program.path_reached {p : Program} {v tr} (h : p.path (v :: tr)) : Reached p v := by
  obtain ⟨s, start, r⟩ := Program.path_reaches h
  exact r.within (I := Reached p) (fun _ r _ step => .step r step) (.start start)

theorem BranchContext.shown_sound {c : BranchContext} {j all m e} (reached : ∀ v, Reached c.base v → all.Mem v)
    (fits : j.form.fits (legal.steps c.base) j.reads all m = true) (h : c.shown j m e = true) :
    e.Shows c.base j.Says j.form := by
  have value {f m} (fits : Branch.fits (legal.steps c.base) j.reads all f m = true) {v} (r : Reached c.base v)
      (h : (!f.value (legal.steps c.base) j.reads m v) = true) : ¬ f.At c.base j.Says v := fun at_ => by
    rw [(Branch.value_iff (fun _ _ => JudgedB.reads_iff) (fun _ r _ step => .step r step) reached f m fits v r).mpr at_] at h
    cases h
  cases e with
  | start v =>
    simp only [BranchContext.shown, Bool.and_eq_true] at h
    have start := mem_iff.mp h.1
    exact ⟨start, value fits (.start start) h.2⟩
  | path tr =>
    simp only [BranchContext.shown] at h
    split at h
    · rename_i f r m v rest form
      rw [form] at fits
      simp only [Branch.fits, Bool.and_eq_true] at fits h
      have path := (legal_sound h.1).1
      exact ⟨f, form, path, v, rfl, value fits.1 (Program.path_reached path) h.2⟩
    · cases h
  | run l =>
    simp only [BranchContext.shown] at h
    split at h
    · rename_i f r m form
      rw [form] at fits
      simp only [Branch.fits, Bool.and_eq_true] at fits h
      obtain ⟨⟨⟨start, steps⟩, goes⟩, never⟩ := h
      have b : c.base.Behaves l.run := ⟨mem_iff.mp start, fun n => by
        have := List.all_eq_true.mp steps _ (l.steps.run_mem n)
        rw [Loop.run_steps] at this
        exact Program.goes_iff.mp this⟩
      exact ⟨f, form, b, goesOn_sound goes, fun n => value fits.1 (b.reached n) (List.all_eq_true.mp never _ (l.run_mem n))⟩
    · cases h

def failsB (c : BranchContext) (k : Occurrence) (all : Tree) (m : Marks) (e : Failing) : Bool :=
  match c.at_ k with
  | none => false
  | some j => c.decided j all m && c.shown j m e

/-- **The property fails**, for a safe model and any proof that `all` has every reachable state. -/
theorem violationB_in {g m scope c k all x e} (bound : BoundB g m scope c) (safe : SafeP g m scope [] [])
    (reached : ∀ v, Reached c.base v → all.Mem v) (h : failsB c k all x e = true) : ViolationB g m scope k e := by
  unfold failsB at h
  split at h
  · cases h
  · rename_i j at_
    obtain ⟨mem, place⟩ := BranchContext.at_some at_
    simp only [BranchContext.decided, Bool.and_eq_true] at h
    exact ⟨c, bound, safe, j, mem, place, fun v r => JudgedB.answered_iff.mp (Tree.every_mem h.1.1 (reached v r)),
      BranchContext.shown_sound reached h.1.2 h.2⟩

theorem violationB {g m scope c k all x e} (bound : BoundB g m scope c) (safe : SafeP g m scope [] [])
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (h : failsB c k all x e = true) :
    ViolationB g m scope k e :=
  violationB_in bound safe (reached_mem starts body) h

/-- **No certificate proves a property that fails**, whatever the certificate says. -/
theorem refusesB {g m scope scope' c ks ps bs k e all x} (bound : BoundB g m scope c) (older : SafeB g m scope ks ps bs)
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (bad : ViolationB g m scope' k e) :
    provesB c k all x = false :=
  Bool.eq_false_iff.mpr fun h => exclusiveB (holdsB bound older starts body h) List.mem_cons_self bad

/-- And none shows a failure of one that holds. -/
theorem acceptsB {g m scope scope' c ks ps bs k e all x} (bound : BoundB g m scope c) (safe : SafeP g m scope [] [])
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (good : SafeB g m scope' ks ps bs)
    (mem : k ∈ bs) : failsB c k all x e = false :=
  Bool.eq_false_iff.mpr fun h => exclusiveB good mem (violationB bound safe starts body h)

/-- The property has a predicate without a value at a start of the model. -/
def faultsB (c : BranchContext) (k : Occurrence) (v : V) : Bool :=
  mem v c.base.starts && match c.at_ k with | some j => !j.answered v | none => false

theorem faultsB_sound {c : BranchContext} {k v} (h : faultsB c k v = true) :
    ∃ j ∈ c.judged, j.at_ = k ∧ ¬ c.Holds j ∧ ∀ e, ¬ c.Fails j e := by
  simp only [faultsB, Bool.and_eq_true] at h
  obtain ⟨start, h⟩ := h
  split at h
  · rename_i j e
    obtain ⟨mem, place⟩ := BranchContext.at_some e
    refine ⟨j, mem, place, BranchContext.unanswered (.start (mem_iff.mp start)) fun a => ?_⟩
    rw [JudgedB.answered_iff.mpr a] at h
    cases h
  · cases h

end F0.V11
