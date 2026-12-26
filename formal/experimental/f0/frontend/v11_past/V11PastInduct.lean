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

def cells (A : Nat → Bool) : Past Nat → List Memo
  | .atom i => [.node (A i) .leaf .leaf]
  | .not p => (cells A p).map fun l => .node (!l.now) l .leaf
  | .and p q => (cells A p).flatMap fun l => (cells A q).map fun r => .node (l.now && r.now) l r
  | .or p q => (cells A p).flatMap fun l => (cells A q).map fun r => .node (l.now || r.now) l r
  | .implies p q => (cells A p).flatMap fun l => (cells A q).map fun r => .node (!l.now || r.now) l r
  | .since p q => (cells A p).flatMap fun l => (cells A q).flatMap fun r => fork l r
  | .once p | .historically p | .prevDistinct p | .previously p | .weakPreviously p =>
    (cells A p).flatMap fun l => fork l .leaf

theorem fork_mem {b l r} : Memo.node b l r ∈ fork l r := by cases b <;> simp [fork]

theorem first_mem {A B : Nat → Bool} {f : Past Nat} (eq : ∀ i ∈ f.atoms, A i = B i) :
    f.first A ∈ cells B f := by
  induction f <;> simp only [Past.first, cells, Past.atoms, List.forall_mem_append] at *
  · exact List.mem_singleton.mpr (by rw [eq _ List.mem_cons_self])
  · exact List.mem_map.mpr ⟨_, by apply_assumption; assumption, rfl⟩
  all_goals
    first
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; exact eq.1,
        List.mem_map.mpr ⟨_, by apply_assumption; exact eq.2, rfl⟩⟩
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; exact eq.1,
        List.mem_flatMap.mpr ⟨_, by apply_assumption; exact eq.2, fork_mem⟩⟩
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
        List.mem_flatMap.mpr ⟨_, by apply_assumption; exact eq.2, fork_mem⟩⟩
    | exact List.mem_flatMap.mpr ⟨_, by apply_assumption; assumption, fork_mem⟩

end F0.V11.PastInduct
