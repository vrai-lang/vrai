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

end F0.V11.PastInduct
