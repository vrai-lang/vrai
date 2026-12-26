import V11Prob
import V11ChanceCert
import V11BranchCert

/-!
# Certificates for properties about chances

A certificate has two lists of numbers for the states (`Odds`). `draws` has a number where every scheduler has a chance to reach the
goal. `leads` has one where some path reaches its target: the goal for `positively_exists`, and for `almost_surely` a state without a
number in `draws`, on a way that has not seen the goal. What the numbers must satisfy is `Draws` and `Leads` of `V11ChanceCert`.

The kernel computes the choices of each state itself, by `Program.choices`, and checks both lists against them. So one
certificate decides the question at every state, and `Odds.sound` says that what it then reads is the answer for all weights.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)
open SourceSem (Res)

structure Odds where
  draws : Map Nat
  leads : Map Nat

/-! ## The numbers -/

/-- The number at `v` is right for a goal that every scheduler has a chance to reach. -/
def drawsAt (choices : V → List (List V)) (r : Map Nat) (Q : V → Bool) (v : V) : Bool :=
  match r.find v with
  | some n => Q v || (!(choices v).isEmpty && (choices v).all fun os => os.any (under r n))
  | none => !Q v && ((choices v).isEmpty || (choices v).any fun os => os.all fun o => (r.find o).isNone)

/-- The number at `v` is right for the target `T`, on paths that go on from where `G` is true. -/
def leadsAt (choices : V → List (List V)) (r : Map Nat) (T G : V → Bool) (v : V) : Bool :=
  match r.find v with
  | some n => T v || (G v && (choices v).any fun os => os.any (under r n))
  | none => !T v && (!G v || (choices v).all fun os => os.all fun o => (r.find o).isNone)

def Odds.fits (x : Odds) (choices : V → List (List V)) (Q : V → Bool) (all : Tree) : Question → Bool
  | .positivelyAll => all.every (drawsAt choices x.draws Q)
  | .positivelyExists => all.every (leadsAt choices x.leads Q fun _ => true)
  | .almostSurely => all.every (drawsAt choices x.draws Q) &&
      all.every (leadsAt choices x.leads (fun v => (x.draws.find v).isNone) (!Q ·))

/-- What the certificate says of the question at `v`. -/
def Odds.value (x : Odds) (v : V) : Question → Bool
  | .positivelyAll => (x.draws.find v).isSome
  | .positivelyExists => (x.leads.find v).isSome
  | .almostSurely => (x.leads.find v).isNone

theorem under_iff {r : Map Nat} {n w} : under r n w = true ↔ ∃ k, r.find w = some k ∧ k < n := by
  unfold under
  split
  · rename_i k e
    simp only [Nat.blt_eq, e, Option.some.injEq, exists_eq_left']
  · rename_i e
    simp [e]

section
variable {choices : V → List (List V)} {P : V → Prop} {Q : V → Bool} {I : V → Prop}

theorem drawsAt_iff {r : Map Nat} {v} (same : Q v = true ↔ P v) :
    drawsAt choices r Q v = true ↔ Draws choices P (r.find ·) v := by
  unfold drawsAt Draws
  split
  · rename_i n e
    simp only [e, Bool.or_eq_true, same, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      List.any_eq_true, under_iff]
  · rename_i e
    simp only [e, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, same, Bool.or_eq_true, List.isEmpty_iff,
      List.any_eq_true, List.all_eq_true, Option.isNone_iff_eq_none]

theorem leadsAt_iff {r : Map Nat} {T G : V → Bool} {T' G' : V → Prop} {v} (target : T v = true ↔ T' v) (goes : G v = true ↔ G' v) :
    leadsAt choices r T G v = true ↔ Leads choices T' G' (r.find ·) v := by
  unfold leadsAt Leads
  split
  · rename_i n e
    simp only [e, Bool.or_eq_true, target, goes, Bool.and_eq_true, List.any_eq_true, under_iff]
  · rename_i e
    simp only [e, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, target, goes, Bool.or_eq_true, List.all_eq_true,
      Option.isNone_iff_eq_none]

/-- **A right certificate has the answer at every known state**, yes or no, for all weights. -/
theorem Odds.sound {x : Odds} {all : Tree} {q : Question} (known : Known choices I) (every : ∀ v, I v → all.Mem v)
    (same : ∀ v, Q v = true ↔ P v) (h : x.fits choices Q all q = true) {v} (hv : I v) :
    (x.value v q = true → q.Always choices P v) ∧ (x.value v q = false → q.Never choices P v) := by
  cases q with
  | positivelyAll =>
    have r : ∀ v, I v → Draws choices P (x.draws.find ·) v := fun v hv => (drawsAt_iff (same v)).mp (Tree.every_mem h (every v hv))
    exact ⟨all_yes known r hv, fun no => all_no known r hv (Option.isSome_eq_false_iff.mp no |> Option.isNone_iff_eq_none.mp)⟩
  | positivelyExists =>
    have t : ∀ v, I v → Leads choices P (fun _ => True) (x.leads.find ·) v := fun v hv =>
      (leadsAt_iff (same v) (by simp)).mp (Tree.every_mem h (every v hv))
    exact ⟨exists_yes known t hv, fun no => exists_no known t hv (Option.isSome_eq_false_iff.mp no |> Option.isNone_iff_eq_none.mp)⟩
  | almostSurely =>
    simp only [Odds.fits, Bool.and_eq_true] at h
    have r : ∀ v, I v → Draws choices P (x.draws.find ·) v := fun v hv => (drawsAt_iff (same v)).mp (Tree.every_mem h.1 (every v hv))
    have t : ∀ v, I v → Trap P (x.draws.find ·) choices (x.leads.find ·) v := fun v hv =>
      (leadsAt_iff Option.isNone_iff_eq_none (by rw [Bool.not_eq_true', ← Bool.not_eq_true, same])).mp
        (Tree.every_mem h.2 (every v hv))
    exact ⟨fun yes => surely_yes known r t hv (Option.isNone_iff_eq_none.mp yes),
      fun no => surely_no known r t hv (Option.isNone_eq_false_iff.mp no)⟩

end

/-! ## The reachable states -/

def Tree.list : Tree → List V
  | .leaf => []
  | .node l v r => l.list ++ v :: r.list

theorem Tree.mem_list {v : V} : ∀ {t : Tree}, t.Mem v → v ∈ t.list
  | .node l w r, h => by
    simp only [Tree.list, List.mem_append, List.mem_cons]
    rcases h with h | h | h
    · exact .inl (mem_list h)
    · exact .inr (.inl h)
    · exact .inr (.inr (mem_list h))

/-- The reachable states of a safe model are closed under the choices, and finitely many if a tree has them all. -/
theorem known_reached {p : Program} {all : Tree} (safe : p.Safe) (reached : ∀ v, Reached p v → all.Mem v) :
    Known p.choices (Reached p) where
  closed v r os hos o ho := by
    have d := safe v r
    unfold Program.diagnostic at d
    split at d
    · rename_i ws f e
      exact .step r ((Program.choices_edges e o).mpr ⟨os, hos, ho⟩)
    · cases d
    · cases d
  finite := ⟨all.list, fun v r => Tree.mem_list (reached v r)⟩

/-! ## A property that holds, and one that fails -/

def JudgedD.reads (j : JudgedD) (v : V) : Bool := match j.truth v with | .ok b => b | _ => false

theorem JudgedD.reads_iff {j : JudgedD} {v} : j.reads v = true ↔ j.Goal v := by
  unfold JudgedD.reads JudgedD.Goal
  split
  · rename_i b e
    rw [e]
    simp
  · rename_i no
    simp only [Bool.false_eq_true, false_iff]
    exact no true

def JudgedD.answered (j : JudgedD) (v : V) : Bool := isOk (j.truth v)

theorem JudgedD.answered_iff {j : JudgedD} {v} : j.answered v = true ↔ j.Answers v := isOk_iff

/-- Has the model no constraint? Then a claim that it is safe is about every reachable state. -/
def ProbContext.free (c : ProbContext) : Bool := c.older.older.older.refined.steps.context.constraints.isEmpty

theorem ProbContext.base_safe {g m scope c} (bound : BoundD g m scope c) (safe : SafeP g m scope [] []) (free : c.free = true) :
    c.base.Safe := by
  obtain ⟨_, _, ⟨t, whole, all, _⟩, _⟩ := safe
  cases Except.ok.inj ((boundT_of_boundP (boundP_of_boundW (boundW_of_boundD bound))).1.symm.trans whole.1)
  have states := all.1.1
  unfold Context.Safe at states
  rw [List.isEmpty_iff.mp free] at states
  exact states

/-- The model is free of constraints, the goal has a value at every state, and the certificate is right. -/
def ProbContext.decided (c : ProbContext) (j : JudgedD) (all : Tree) (x : Odds) : Bool :=
  c.free && (all.every j.answered && x.fits c.base.choices j.reads all j.ask)

/-- The property at a place that is judged here. -/
def ProbContext.at_ (c : ProbContext) (k : Occurrence) : Option JudgedD := c.judged.find? fun j => decide (j.at_ = k)

theorem ProbContext.at_some {c : ProbContext} {k j} (h : c.at_ k = some j) : j ∈ c.judged ∧ j.at_ = k :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

def provesD (c : ProbContext) (k : Occurrence) (all : Tree) (x : Odds) : Bool :=
  match c.at_ k with
  | none => false
  | some j => c.decided j all x && c.base.starts.all (x.value · j.ask)

/-- Does the property fail at the start `v`? -/
def failsD (c : ProbContext) (k : Occurrence) (all : Tree) (x : Odds) (v : V) : Bool :=
  match c.at_ k with
  | none => false
  | some j => c.decided j all x && (mem v c.base.starts && !x.value v j.ask)

/-- **One more property holds**, over any tree with every reachable state. Start with `safeD_nil` and what `SafeP` says of the
model. -/
theorem holdsD_in {g m scope c qs k all x} (bound : BoundD g m scope c) (older : SafeD g m scope qs)
    (reached : ∀ v, Reached c.base v → all.Mem v) (h : provesD c k all x = true) : SafeD g m scope (k :: qs) := by
  obtain ⟨d, b, safe, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · unfold provesD at h
    split at h
    · cases h
    · rename_i j e
      obtain ⟨mem, place⟩ := ProbContext.at_some e
      simp only [ProbContext.decided, Bool.and_eq_true] at h
      exact ⟨j, mem, place, fun v r => JudgedD.answered_iff.mp (Tree.every_mem h.1.2.1 (reached v r)), fun v start =>
        (Odds.sound (known_reached (ProbContext.base_safe bound safe h.1.1) reached) reached (fun _ => JudgedD.reads_iff) h.1.2.2
          (.start start)).1 (List.all_eq_true.mp h.2 v start)⟩
  · exact holds i mem

/-- The same for a search tree with every start and every step. -/
theorem holdsD {g m scope c qs k all x} (bound : BoundD g m scope c) (older : SafeD g m scope qs)
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (h : provesD c k all x = true) :
    SafeD g m scope (k :: qs) :=
  holdsD_in bound older (reached_mem starts body) h

/-- **The property fails**, for a safe model. -/
theorem violationD_in {g m scope c k all x v} (bound : BoundD g m scope c) (safe : SafeP g m scope [] [])
    (reached : ∀ v, Reached c.base v → all.Mem v) (h : failsD c k all x v = true) : ViolationD g m scope k v := by
  unfold failsD at h
  split at h
  · cases h
  · rename_i j e
    obtain ⟨mem, place⟩ := ProbContext.at_some e
    simp only [ProbContext.decided, Bool.and_eq_true, Bool.not_eq_true'] at h
    have start := mem_iff.mp h.2.1
    exact ⟨c, bound, safe, j, mem, place, fun v r => JudgedD.answered_iff.mp (Tree.every_mem h.1.2.1 (reached v r)),
      start, (Odds.sound (known_reached (ProbContext.base_safe bound safe h.1.1) reached) reached (fun _ => JudgedD.reads_iff)
        h.1.2.2 (.start start)).2 h.2.2⟩

theorem violationD {g m scope c k all x v} (bound : BoundD g m scope c) (safe : SafeP g m scope [] [])
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (h : failsD c k all x v = true) :
    ViolationD g m scope k v :=
  violationD_in bound safe (reached_mem starts body) h

/-! ## No certificate for the other verdict -/

/-- **No certificate proves a property that fails**, whatever the certificate says. -/
theorem refusesD {g m scope scope' c qs k v all x} (bound : BoundD g m scope c) (older : SafeD g m scope qs)
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (bad : ViolationD g m scope' k v) :
    provesD c k all x = false :=
  Bool.eq_false_iff.mpr fun h => exclusiveD (holdsD bound older starts body h) List.mem_cons_self bad

/-- And none shows a failure of one that holds. -/
theorem acceptsD {g m scope scope' c qs k v all x} (bound : BoundD g m scope c) (safe : SafeP g m scope [] [])
    (starts : c.base.starts.all all.has = true) (body : Clean c.base all all) (good : SafeD g m scope' qs) (mem : k ∈ qs) :
    failsD c k all x v = false :=
  Bool.eq_false_iff.mpr fun h => exclusiveD good mem (violationD bound safe starts body h)

/-- The goal has no value at a start of the model. -/
def faultsD (c : ProbContext) (k : Occurrence) (v : V) : Bool :=
  mem v c.base.starts && match c.at_ k with | some j => !j.answered v | none => false

theorem faultsD_sound {c : ProbContext} {k v} (h : faultsD c k v = true) :
    ∃ j ∈ c.judged, j.at_ = k ∧ ¬ c.Holds j ∧ ∀ w, ¬ c.Fails j w := by
  simp only [faultsD, Bool.and_eq_true] at h
  obtain ⟨start, h⟩ := h
  split at h
  · rename_i j e
    obtain ⟨mem, place⟩ := ProbContext.at_some e
    refine ⟨j, mem, place, ProbContext.unanswered (.start (mem_iff.mp start)) fun a => ?_⟩
    rw [JudgedD.answered_iff.mpr a] at h
    cases h
  · cases h

end F0.V11
