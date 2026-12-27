import V11PastCert

/-!
# Induction on the history of a behavior

The invariant can depend on the state and the bits, but the program sees only the state.
In particular, even an implicit stutter advances the monitor. A property also owes a value
for every atom at every reachable state, including atoms under false guards.
-/

namespace F0.V11.PastInduct

def Keeps (j : JudgedP) (f : Past Nat) (I : V → Memo → Prop) (v w : V) : Prop :=
  ∀ m, I v m → I w (f.next (j.reads · w) (v.same w) m)

theorem holds {c : PastContext} {j : JudgedP} {f : Past Nat} (form : j.form = .always f)
    (I : V → Memo → Prop)
    (start : ∀ v ∈ c.base.starts, I v (f.first (j.reads · v)))
    (step : ∀ v, Reached c.base v → ∀ w ∈ c.base.edges v, Keeps j f I v w)
    (stay : ∀ v, Reached c.base v → Keeps j f I v v)
    (answers : ∀ v, Reached c.base v → j.Answers v)
    (root : ∀ v m, I v m → m.now = true) : c.Holds j := by
  refine ⟨answers, fun σ b _ => ?_⟩
  unfold JudgedP.Sat
  rw [form, Timed.Sat]
  intro n
  apply (memo_sat (A := j.reads) (fun _ _ => JudgedP.reads_iff) f n).mp
  apply root (σ n)
  induction n with
  | zero => exact start _ b.1
  | succ n ih =>
    rw [Past.memo]
    rcases b.2 n with e | edge
    · rw [e]
      exact stay _ (b.reached n) _ ih
    · exact step _ (b.reached n) _ edge _ ih

/-! ## Boolean cells

Only the cells at temporal operators need to vary independently. The other bits are
functions of those cells and the atoms at the current state. Splitting the Boolean
cells overapproximates histories, without exploring paths or storing program states.
The updates themselves are always the original `first` and `next`. -/

def fork (l r : Memo) : List Memo := [.node false l r, .node true l r]

/-- Try both prior bits, keeping just one case when the current children force the result. -/
def outcomes (l r : Memo) (update : Bool → Bool) : List Memo :=
  if update false = update true then [.node (update false) l r] else fork l r

def cells (A : Nat → Bool) : Past Nat → List Memo
  | .atom i => [.node (A i) .leaf .leaf]
  | .not p => (cells A p).map fun l => .node (!l.now) l .leaf
  | .and p q => (cells A p).flatMap fun l => (cells A q).map fun r => .node (l.now && r.now) l r
  | .or p q => (cells A p).flatMap fun l => (cells A q).map fun r => .node (l.now || r.now) l r
  | .implies p q => (cells A p).flatMap fun l => (cells A q).map fun r => .node (!l.now || r.now) l r
  | .since p q => (cells A p).flatMap fun l => (cells A q).flatMap fun r =>
    outcomes l r fun old => r.now || (l.now && old)
  | .once p => (cells A p).flatMap fun l => outcomes l .leaf fun old => l.now || old
  | .historically p => (cells A p).flatMap fun l => outcomes l .leaf fun old => l.now && old
  | .prevDistinct p | .previously p | .weakPreviously p =>
    (cells A p).flatMap fun l => fork l .leaf

theorem fork_mem {b l r} : Memo.node b l r ∈ fork l r := by cases b <;> simp [fork]

theorem outcome_mem {l r} (update : Bool → Bool) (old : Bool) :
    Memo.node (update old) l r ∈ outcomes l r update := by
  unfold outcomes
  split
  · cases old <;> simp_all
  · exact fork_mem

theorem once_mem (l : Memo) (old : Bool) :
    Memo.node (l.now || old) l .leaf ∈ outcomes l .leaf (fun b => l.now || b) :=
  outcome_mem (fun b => l.now || b) old

theorem hist_mem (l : Memo) (old : Bool) :
    Memo.node (l.now && old) l .leaf ∈ outcomes l .leaf (fun b => l.now && b) :=
  outcome_mem (fun b => l.now && b) old

theorem since_mem (l r : Memo) (old : Bool) :
    Memo.node (r.now || (l.now && old)) l r ∈ outcomes l r (fun b => r.now || (l.now && b)) :=
  outcome_mem (fun b => r.now || (l.now && b)) old

theorem first_mem {A B : Nat → Bool} {f : Past Nat} (eq : ∀ i ∈ f.atoms, A i = B i) :
    f.first A ∈ cells B f := by
  have once (l : Memo) : Memo.node l.now l .leaf ∈ outcomes l .leaf (fun old => l.now || old) := by
    simpa using once_mem l false
  have hist (l : Memo) : Memo.node l.now l .leaf ∈ outcomes l .leaf (fun old => l.now && old) := by
    simpa using hist_mem l true
  have since (l r : Memo) : Memo.node r.now l r ∈ outcomes l r (fun old => r.now || (l.now && old)) := by
    simpa using since_mem l r false
  induction f <;> simp only [Past.first, cells, Past.atoms, List.forall_mem_append] at *
  · exact List.mem_singleton.mpr (by rw [eq _ List.mem_cons_self])
  · exact List.mem_map.mpr ⟨_, by apply_assumption; assumption, rfl⟩
  all_goals
    first
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; exact eq.1,
        List.mem_map.mpr ⟨_, by apply_assumption; exact eq.2, rfl⟩⟩
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; exact eq.1,
        List.mem_flatMap.mpr ⟨_, by apply_assumption; exact eq.2, since _ _⟩⟩
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; assumption, once _⟩
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; assumption, hist _⟩
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; assumption, fork_mem⟩

theorem next_mem {A B : Nat → Bool} {f : Past Nat} (eq : ∀ i ∈ f.atoms, A i = B i) (same : Bool) (m : Memo) :
    f.next A same m ∈ cells B f := by
  induction f generalizing m <;> simp only [Past.next, cells, Past.atoms, List.forall_mem_append] at *
  · exact List.mem_singleton.mpr (by rw [eq _ List.mem_cons_self])
  · exact List.mem_map.mpr ⟨_, by apply_assumption; assumption, rfl⟩
  all_goals
    first
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; exact eq.1,
        List.mem_map.mpr ⟨_, by apply_assumption; exact eq.2, rfl⟩⟩
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; exact eq.1,
        List.mem_flatMap.mpr ⟨_, by apply_assumption; exact eq.2, since_mem _ _ m.now⟩⟩
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; assumption, once_mem _ m.now⟩
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; assumption, hist_mem _ m.now⟩
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; assumption, fork_mem⟩

/-! ## Formulas that need only the preceding position -/

/-- With no more previous operators allowed, only a state predicate remains. -/
def localAt (previous : Bool) : Past Nat → Bool
  | .atom _ => true
  | .not p => localAt previous p
  | .and p q | .or p q | .implies p q => localAt previous p && localAt previous q
  | .previously p | .weakPreviously p => previous && localAt false p
  | _ => false

/-- A state predicate has one possible memo. For a formula looking back at most one
position, the next memo is independent of all earlier positions and of state equality.
Thus the source's initial memo can stand in for every history in the step check. -/
theorem local_next {A B : Nat → Bool} {f : Past Nat} {m : Memo} {previous : Bool}
    (short : localAt previous f = true) (mem : m ∈ cells A f) (same : Bool) :
    (previous = false → m = f.first A) ∧ f.next B same m = f.next B false (f.first A) := by
  induction f generalizing m previous with
  | atom i =>
    simp only [cells, List.mem_singleton] at mem
    subst m
    exact ⟨fun _ => rfl, rfl⟩
  | not p ih =>
    simp only [cells, localAt] at mem short
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp mem
    obtain ⟨now, step⟩ := ih short hl
    exact ⟨fun e => by rw [now e]; rfl, by simp only [Past.next, Past.first, Memo.left, step]⟩
  | and p q ih jh | or p q ih jh | implies p q ih jh =>
    simp only [cells, localAt] at mem short
    obtain ⟨l, hl, rest⟩ := List.mem_flatMap.mp mem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp rest
    obtain ⟨left, right⟩ := Bool.and_eq_true _ _ |>.mp short
    obtain ⟨ln, ls⟩ := ih left hl
    obtain ⟨rn, rs⟩ := jh right hr
    exact ⟨fun e => by rw [ln e, rn e]; rfl, by simp only [Past.next, Past.first, Memo.left, Memo.right, ls, rs]⟩
  | previously p ih | weakPreviously p ih =>
    simp only [cells, localAt] at mem short
    obtain ⟨l, hl, forked⟩ := List.mem_flatMap.mp mem
    obtain ⟨available, plain⟩ := Bool.and_eq_true _ _ |>.mp short
    obtain ⟨now, step⟩ := ih plain hl
    rw [now rfl] at step
    refine ⟨by simp [available], ?_⟩
    simp only [fork, List.mem_cons, List.not_mem_nil, or_false] at forked
    rcases forked with rfl | rfl <;> simp only [Past.next, Past.first, Memo.left, step, now rfl]
  | once | historically | since | prevDistinct => simp [localAt] at short

/-- Only a previous *distinct* position needs an equality test on program states. -/
def observesChange : Past Nat → Bool
  | .atom _ => false
  | .prevDistinct _ => true
  | .not p | .once p | .historically p | .previously p | .weakPreviously p => observesChange p
  | .and p q | .or p q | .implies p q | .since p q => observesChange p || observesChange q

theorem next_independent {f : Past Nat} {A : Nat → Bool} {m : Memo}
    (blind : observesChange f = false) (same : Bool) :
    f.next A same m = f.next A false m := by
  induction f generalizing m with
  | atom => rfl
  | prevDistinct => simp [observesChange] at blind
  | not p ih | once p ih | historically p ih | previously p ih | weakPreviously p ih =>
    simp only [observesChange] at blind
    simp only [Past.next, ih blind]
  | and p q ih jh | or p q ih jh | implies p q ih jh | since p q ih jh =>
    simp only [observesChange, Bool.or_eq_false_iff] at blind
    simp only [Past.next, ih blind.1, jh blind.2]

/-- How many preceding positions the nested previous operators can refer to.
Other operators may remember more history, but do not delay their operands. -/
def previousDepth : Past Nat → Nat
  | .atom _ => 0
  | .not p | .once p | .historically p | .prevDistinct p => previousDepth p
  | .and p q | .or p q | .implies p q | .since p q => max (previousDepth p) (previousDepth q)
  | .previously p | .weakPreviously p => previousDepth p + 1

/-- Strengthen the invariant by checking the pending bits as stutters bring them
to the root. Induction still checks a separate stutter from every admitted history. -/
def pending (stay : Memo → Memo) : Nat → Memo → Bool
  | 0, _ => true
  | n + 1, m => let t := stay m; t.now && pending stay n t

end F0.V11.PastInduct
