import V11Fast
import V11ConstrainCert

/-!
# Closure by slot within constraints

The table holds the admitted reachable states. A step either leads to a state at its slot, or has
slot 0, which says that the constraints stop it and that its target breaks no invariant. The kernel
checks what slot 0 says (`outside`), so a hint cannot hide a bad state behind a constraint. No table
has a slot 0: slots start at 1, the root.

A step constraint judges a pair. So each slot is that of one step: a target can have its place in the
table from one source and slot 0 from another, and a step constraint that faults on one of them is
found although the target is in the table.
-/

namespace F0.V11.FastC
open SourceSem (Res Failure)
open Fast (fetch mem_fetch Slots)

/-- Where a start, or a step from a source, may lead. Without step constraints a state of the table is
admitted from everywhere, which `Stepped` says once for that state, so it is not asked again. -/
def Lands (c : Context) (all : Tree) (from_ : Option V) (w : V) : Prop :=
  (all.Mem w ∧ (c.steps = [] ∨ c.lets from_ w = .ok true)) ∨
    (c.lets from_ w = .ok false ∧ c.base.sound w = true)

def land (c : Context) (all : Tree) (from_ : Option V) (w : V) (n : Nat) : Bool :=
  match Nat.beq n 0 with
  | true => outside c from_ w
  | false => (match fetch all n with | some v => w.same v | none => false) &&
      (c.steps.isEmpty || admitted c from_ w)

theorem land_mem {c all from_ w n} (h : land c all from_ w n = true) (z : Nat.beq n 0 = false) :
    all.Mem w ∧ (c.steps = [] ∨ c.lets from_ w = .ok true) := by
  unfold land at h
  rw [z] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, admitted_iff] at h
  refine ⟨?_, h.2⟩
  have k := h.1
  split at k
  · rename_i v e
    rw [same_iff.mp k]
    exact mem_fetch e
  · cases k

theorem land_sound {c all from_ w n} (h : land c all from_ w n = true) : Lands c all from_ w := by
  cases z : Nat.beq n 0 with
  | true =>
    unfold land at h
    rw [z] at h
    exact .inr (outside_sound h)
  | false => exact .inl (land_mem h z)

/-- One slot for each step, in order, and nothing left over on either side. -/
def lands (c : Context) (all : Tree) (from_ : Option V) : List V → List Nat → Bool
  | [], [] => true
  | w :: ws, n :: ns => land c all from_ w n && lands c all from_ ws ns
  | _, _ => false

theorem lands_all {c all from_} : ∀ {ws ns}, lands c all from_ ws ns = true →
    ∀ w ∈ ws, Lands c all from_ w
  | [], _, _, _, m => by cases m
  | _ :: _, [], h, _, _ => by cases h
  | x :: ws, n :: ns, h, w, m => by
    simp only [lands, Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact land_sound h.1
    · exact lands_all h.2 w m

/-- A slot other than 0 puts one of the states in the table. -/
theorem lands_some {c all from_} : ∀ {ws ns}, lands c all from_ ws ns = true →
    ns.any (fun n => !Nat.beq n 0) = true → ∃ w ∈ ws, all.Mem w
  | [], [], _, h => by cases h
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: ws, n :: ns, h, k => by
    simp only [lands, Bool.and_eq_true] at h
    cases z : Nat.beq n 0 with
    | true =>
      simp only [List.any_cons, z, Bool.not_true, Bool.false_or] at k
      obtain ⟨w, m, i⟩ := lands_some h.2 k
      exact ⟨w, List.mem_cons_of_mem _ m, i⟩
    | false => exact ⟨x, List.mem_cons_self, (land_mem h.1 z).1⟩

/-- The state constraints admit this state, it has no failure, and each of its steps leads where its
slot says. The step and the deadlock check are those of the raw model. -/
def step (c : Context) (all : Tree) (v : V) (ns : List Nat) : Bool :=
  admitted c none v && match c.base.look v with
    | .ok (ws, none) => lands c all (some v) ws ns
    | _ => false

def Stepped (c : Context) (all : Tree) (v : V) : Prop :=
  c.lets none v = .ok true ∧
    ∃ ws, c.base.look v = .ok (ws, none) ∧ ∀ w ∈ ws, Lands c all (some v) w

def Covered (c : Context) (all t : Tree) : Prop := ∀ v, t.Mem v → Stepped c all v

theorem step_sound {c all v ns} (h : step c all v ns = true) : Stepped c all v := by
  simp only [step, Bool.and_eq_true] at h
  refine ⟨admitted_iff.mp h.1, ?_⟩
  have k := h.2
  split at k
  · rename_i ws e; exact ⟨ws, e, lands_all k⟩
  · cases k

def cover (c : Context) (all : Tree) : Tree → Slots → Bool
  | .leaf, .leaf => true
  | .node l v r, .node a ns b => cover c all l a && (step c all v ns && cover c all r b)
  | _, _ => false

theorem covered {c all} : ∀ {t s}, cover c all t s = true → Covered c all t
  | .leaf, _, _, _, m => m.elim
  | .node _ _ _, .leaf, h, _, _ => by cases h
  | .node l w r, .node a ns b, h, v, m => by
    simp only [cover, Bool.and_eq_true] at h
    rcases m with m | rfl | m
    · exact covered h.1 v m
    · exact step_sound h.2.1
    · exact covered h.2.2 v m

theorem Covered.node {c all l v r} (a : Covered c all l) (b : Stepped c all v)
    (d : Covered c all r) : Covered c all (.node l v r) := by
  intro w m
  rcases m with m | rfl | m
  · exact a w m
  · exact b
  · exact d w m

/-- There is a constraint, every start is where its slot says, and one is in the table. -/
def starts (c : Context) (all : Tree) (ns : List Nat) : Bool :=
  !c.constraints.isEmpty && (ns.any (fun n => !Nat.beq n 0) && lands c all none c.base.starts ns)

theorem closed {c : Context} {all ns} (first : starts c all ns = true)
    (body : Covered c all all) : c.Safe := by
  simp only [starts, Bool.and_eq_true, Bool.not_eq_true'] at first
  obtain ⟨some, real, first⟩ := first
  have kept : ∀ {from_ w}, all.Mem w → (c.steps = [] ∨ c.lets from_ w = .ok true) →
      c.lets from_ w = .ok true := by
    intro from_ w m h
    rcases h with h | h
    · rw [Context.lets_stepless h, ← Context.lets_none]; exact (body w m).1
    · exact h
  have edge : ∀ {from_ w}, Lands c all from_ w → c.Boundary from_ w := fun h =>
    h.elim (fun k => .inl (kept k.1 k.2)) .inr
  have only : ∀ {from_ w}, Lands c all from_ w → c.lets from_ w = .ok true → all.Mem w := by
    intro from_ w h ok
    rcases h with h | h
    · exact h.1
    · rw [h.1] at ok; cases ok
  have next : ∀ v, all.Mem v → c.base.diagnostic v = .ok none ∧
      ∀ w ∈ c.base.edges v, Lands c all (.some v) w := by
    intro v m
    obtain ⟨_, ws, e, k⟩ := body v m
    refine ⟨by simp only [Program.diagnostic, e], fun w hw => ?_⟩
    simp only [Program.edges, e, mem_dedup] at hw
    exact k w hw
  have inside : ∀ v, c.Within v → all.Mem v := by
    intro v h
    induction h with
    | start h ok => exact only (lands_all first _ h) ok
    | step _ e ok ih => exact only ((next _ ih).2 _ e) ok
  rw [Context.filtered (by intro e; simp [e] at some)]
  obtain ⟨v, hv, m⟩ := lands_some first real
  exact ⟨⟨v, hv, (body v m).1⟩, fun v h => edge (lands_all first v h),
    fun v h => ⟨(next v (inside v h)).1, fun w hw => edge ((next v (inside v h)).2 w hw)⟩⟩

/-- The model is safe within its constraints. -/
theorem safe {g m scope c all ns} (bound : BoundC g m scope c) (first : starts c all ns = true)
    (body : Covered c all all) : SafeC g m scope := ⟨c, bound, closed first body⟩

end F0.V11.FastC
