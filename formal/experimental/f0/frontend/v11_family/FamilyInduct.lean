import FamilyClose

/-!
# Safe at every size, from an inductive invariant

`obligations` makes a list for a program and some clauses: each clause holds of the first state, each step from a state on which all clauses hold
keeps each clause, there is a first state, and, if deadlock is checked, there is a step. Each entry is formulas that are to
contradict each other. If all have certificates, the program is safe for every positive number of atoms (`safe_symbolic`).

The clauses are the declared invariants and any more that somebody adds. The theorem is about the declared ones only. A clause that is
wrong or missing leaves an entry without a certificate, and nothing is claimed.
-/

namespace F0.V11.Family
open SourceSem (Gap Res)


/-- Fuel for the checks of the text. -/
def fuel : Nat := 250

/-- Formulas about the state and `names` names that are to contradict each other. -/
structure Goal where
  names : Nat
  hyps : List Hyp

def Goal.closes (S : Kd) (g : Goal) (c : Cert) : Bool :=
  Nat.blt 0 g.names && g.hyps.all (fun h => h.names.all fun k => Nat.blt k g.names) && closed S c g.names g.hyps

def Closes (S : Kd) (gs : List Goal) : Prop := ∀ g ∈ gs, ∃ c, g.closes S c = true

theorem closes_nil {S} : Closes S [] := fun _ m => by cases m
theorem closes_cons {S g gs} (c : Cert) (h : g.closes S c = true) (k : Closes S gs) : Closes S (g :: gs) := fun x m => by
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨c, h⟩
  · exact k x m

-- Not every lemma mentions an element.
set_option linter.unusedSectionVars false
variable [Elems]

/-- What the program and the clauses are, as text. -/
structure Script where
  fs : List Core
  ts : List Act
  S : Kd
  /-- The bodies of the declared invariants, and then what is added. -/
  clauses : List Core
  init : Act
  next : Act
  stuck : Bool

def bodies (fs : List Core) : List Nat → Option (List Core)
  | [] => some []
  | i :: is => match nth fs i, bodies fs is with
    | some b, some bs => some (b :: bs)
    | _, _ => none

section
variable (t : Script)

/-- No expression has a fault or a gap, and every state has the kind `S`. -/
def Script.fine : Bool := Family.fine t.fs t.ts t.S fuel [] t.init && Family.fine t.fs t.ts t.S fuel [t.S] t.next &&
  t.clauses.all fun e => match kd t.fs fuel [t.S] e with
    | some .bool => true
    | _ => false

/-- That the clauses hold of the state. -/
def before (t : Script) : List Core → Option (List Hyp)
  | [] => some []
  | e :: es => match guard t.fs t.S fuel 0 [.state] e true, before t es with
    | some f, some hs => some (flat [] f ++ hs)
    | _, _ => none

/-- One goal for each clause: that it fails after the path. -/
def after (t : Script) (pre : List Hyp) (q : Path) : List Core → Option (List Goal)
  | [] => some []
  | e :: es => match guard t.fs t.S fuel q.names [q.post] e false, after t pre q es with
    | some f, some gs => some (⟨max 1 q.names, pre ++ (q.hyps.flatMap fun h => flat h.names h.form) ++ flat (own q.names) f⟩ :: gs)
    | _, _ => none

def afterAll (t : Script) (pre : List Hyp) : List Path → Option (List Goal)
  | [] => some []
  | q :: qs => match after t pre q t.clauses, afterAll t pre qs with
    | some gs, some hs => some (gs ++ hs)
    | _, _ => none

/-- That there is no step. -/
def noStep (t : Script) (pre : List Hyp) (Γ : List Cl) (a : Act) : Option Goal := match stuck t.fs t.ts t.S fuel 0 Γ a with
  | some f => if f.under 0 then some ⟨1, pre ++ flat [] f⟩ else none
  | none => none

def starting (t : Script) : Option (List Goal) := match paths t.fs t.ts t.S fuel 0 [] t.init, noStep t [] [] t.init with
  | some qs, some g => (afterAll t [] qs).map (g :: ·)
  | _, _ => none

def stepping (t : Script) : Option (List Goal) := match before t t.clauses with
  | none => none
  | some pre => match paths t.fs t.ts t.S fuel 0 [.state] t.next, if t.stuck then (noStep t pre [.state] t.next).map ([·]) else some [] with
    | some qs, some g => (afterAll t pre qs).map (g ++ ·)
    | _, _ => none

def obligations (t : Script) : Option (List Goal) := match starting t, stepping t with
  | some a, some b => some (a ++ b)
  | _, _ => none
end

mutual
/-- There is a value of the kind. -/
def Kd.full : Kd → Bool
  | .enum n => Nat.blt 0 n
  | .map k => k.full
  | .struct ks => Kd.fulls ks
  | _ => true
def Kd.fulls : List Kd → Bool
  | [] => true
  | k :: ks => k.full && Kd.fulls ks
end

mutual
theorem full_some {N} (pos : 0 < N) : ∀ {k : Kd}, k.full = true → ∃ v, Is N k v
  | .bool, _ => ⟨.bool true, true, rfl⟩
  | .name, _ => ⟨_, 0, pos, rfl⟩
  | .variant, _ => ⟨_, 0, [], rfl⟩
  | .enum _, h => ⟨_, 0, Nat.blt_eq.mp h, rfl⟩
  | .map k, h => by
    obtain ⟨v, i⟩ := full_some pos (k := k) h
    exact ⟨_, fun _ => v, rfl, fun _ _ => i⟩
  | .struct ks, h => by
    obtain ⟨vs, i⟩ := fulls_some pos (ks := ks) h
    exact ⟨_, vs, rfl, i⟩
theorem fulls_some {N} (pos : 0 < N) : ∀ {ks : List Kd}, Kd.fulls ks = true → ∃ vs, IsAll N ks vs
  | [], _ => ⟨[], rfl⟩
  | k :: ks, h => by
    have h := Bool.and_eq_true_iff.mp h
    obtain ⟨v, i⟩ := full_some pos (k := k) h.1
    obtain ⟨vs, j⟩ := fulls_some pos (ks := ks) h.2
    exact ⟨_, v, vs, rfl, i, j⟩
end

/-! ## It is sound -/

/-- What the kernel checks about a family. -/
structure Settled (t : Script) (invs : List Nat) (next init : Nat) : Prop where
  next : nth t.ts next = some t.next
  init : nth t.ts init = some t.init
  declared : ∃ more, (bodies t.fs invs).map (· ++ more) = some t.clauses
  full : t.S.full = true
  fine : t.fine = true
  closes : ∃ gs, obligations t = some gs ∧ Closes t.S gs

section
variable {p : Prog} {t : Script} {N : Nat} {v w : V}

def Holds (p : Prog) (N : Nat) (v : V) (e : Core) : Prop := eval p (budget - 1) [v] (fill N e) = .ok (.bool true)

theorem fuel_ok : 4 * fuel ≤ budget - 1 := Nat.le_of_ble_eq_true rfl

theorem own_flat {ν : Nat → Nat} {d} {f : Form} (u : f.under d = true) (h : holds N v d ν f) : ∀ x ∈ flat (own d) f, x.holds N v ν :=
  flat_holds (own_holds u h)

theorem before_holds (T : p.funcs = fills N t.fs) (s : Is N t.S v) {ν : Nat → Nat} (B : ∀ k, ν k < N) :
    ∀ {es hs}, before t es = some hs → (∀ e ∈ es, Holds p N v e) → ∀ h ∈ hs, h.holds N v ν
  | [], _, h, _, _, m => by cases h; cases m
  | e :: es, _, h, a, x, m => by
    unfold before at h
    split at h <;> cases h
    rename_i e1 e2
    rcases List.mem_append.mp m with m | m
    · have D : Dens p N v 0 ν [.state] [v] := ⟨v, [], rfl, rfl, rfl⟩
      obtain ⟨u, hf⟩ := guard_holds T s e1 B D (a e List.mem_cons_self)
      exact own_flat u hf x m
    · exact before_holds T s B e2 (fun e m => a e (List.mem_cons_of_mem _ m)) x m

theorem Goal.false {S : Kd} {g : Goal} {c} (h : g.closes S c = true) (s : Is N S v) {ν : Nat → Nat} (B : ∀ k, ν k < N) (a : ∀ h ∈ g.hyps, h.holds N v ν) :
    False := by
  simp only [Goal.closes, Bool.and_eq_true] at h
  have pos := Nat.blt_eq.mp h.1.1
  refine closed_sound s h.2 pos (fun x m k => ?_) B a
  have small := List.all_eq_true.mp (List.all_eq_true.mp h.1.2 x m)
  unfold look
  cases e : nth x.names k with
  | none => exact pos
  | some j => exact Nat.blt_eq.mp (small j (nth_mem e))

theorem clause_bool (T : p.funcs = fills N t.fs) (fine : t.fine = true) (s : Is N t.S w) {e} (m : e ∈ t.clauses) :
    ∃ b, eval p (budget - 1) [w] (fill N e) = .ok (.bool b) := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp fine).2 e m
  split at h <;> try cases h
  rename_i k
  have := kd_sound T fuel k (budget - 1) [w] ⟨w, [], rfl, s, rfl⟩
  generalize eval p (budget - 1) [w] (fill N e) = r at this ⊢
  cases r with
  | ok x => obtain ⟨b, rfl⟩ := this; exact ⟨b, rfl⟩
  | _ => exact absurd fuel_ok this

/-- After a path, each clause holds. -/
theorem after_holds (T : p.funcs = fills N t.fs) (fine : t.fine = true) (s : Is N t.S v) (sw : Is N t.S w) {ν : Nat → Nat} (B : ∀ k, ν k < N)
    {pre : List Hyp} (P : ∀ h ∈ pre, h.holds N v ν) {q : Path} (G : q.Gives p N v ν w) :
    ∀ {es gs}, after t pre q es = some gs → (∀ e ∈ es, e ∈ t.clauses) → Closes t.S gs → ∀ e ∈ es, Holds p N w e
  | [], _, _, _, _, _, m => by cases m
  | e :: es, _, h, sub, C, x, m => by
    unfold after at h
    split at h <;> cases h
    rename_i e1 e2
    rcases List.mem_cons.mp m with rfl | m
    · obtain ⟨b, E⟩ := clause_bool T fine sw (sub x List.mem_cons_self)
      cases b with
      | true => exact E
      | false =>
        obtain ⟨c, close⟩ := C _ List.mem_cons_self
        have D : Dens p N v q.names ν [q.post] [w] := ⟨w, [], rfl, G.2, rfl⟩
        obtain ⟨u, hf⟩ := guard_holds T s e1 B D E
        refine (Goal.false close s B ?_).elim
        refine both_hold (both_hold P fun x m => ?_) (own_flat u hf)
        obtain ⟨h, m, i⟩ := List.mem_flatMap.mp m
        exact flat_holds (G.1 h m) x i
    · exact after_holds T fine s sw B P G e2 (fun e m => sub e (List.mem_cons_of_mem _ m)) (fun g m => C g (List.mem_cons_of_mem _ m)) x m

theorem afterAll_mem {pre : List Hyp} {q} : ∀ {qs gs}, afterAll t pre qs = some gs → q ∈ qs → ∃ hs, after t pre q t.clauses = some hs ∧ ∀ g ∈ hs, g ∈ gs
  | [], _, _, m => by cases m
  | r :: qs, _, h, m => by
    unfold afterAll at h
    split at h <;> cases h
    rename_i e1 e2
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, e1, fun g m => List.mem_append_left _ m⟩
    · obtain ⟨hs, e, k⟩ := afterAll_mem e2 m
      exact ⟨hs, e, fun g m => List.mem_append_right _ (k g m)⟩

theorem noStep_false (T : p.funcs = fills N t.fs) (A : p.acts = fillAs N t.ts) (s : Is N t.S v) {ν : Nat → Nat} (B : ∀ k, ν k < N)
    {pre : List Hyp} (P : ∀ h ∈ pre, h.holds N v ν) {Γ env a g k} (h : noStep t pre Γ a = some g) (C : ∃ c, g.closes t.S c = true)
    (D : Dens p N v 0 ν Γ env) (r : run p k env (fillA N a) = .done [] false) : False := by
  unfold noStep at h
  split at h <;> try cases h
  rename_i e
  split at h <;> cases h
  rename_i u
  obtain ⟨c, C⟩ := C
  exact Goal.false C s B (both_hold P (own_flat u (stuck_sound T A s fuel e B D r)))

theorem bodies_mem {fs : List Core} {i} : ∀ {is bs}, bodies fs is = some bs → i ∈ is → ∃ b, nth fs i = some b ∧ b ∈ bs
  | [], _, _, m => by cases m
  | j :: is, _, h, m => by
    unfold bodies at h
    split at h <;> cases h
    rename_i e1 e2
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, e1, List.mem_cons_self⟩
    · obtain ⟨b, e, k⟩ := bodies_mem e2 m
      exact ⟨b, e, List.mem_cons_of_mem _ k⟩

theorem run_done {b : Prop} {Q : V → Prop} {r : Run} (h : Runs b Q r) (hb : b) : ∃ ws, r = .done ws false ∧ ∀ w ∈ ws, Q w := by
  cases r with
  | gap => exact absurd hb h
  | done ws f =>
    cases f with
    | true => exact absurd hb (h.2 rfl)
    | false => exact ⟨ws, rfl, h.1⟩
end

/-- What this proof asks of a family of programs: that it is the text of `t`, and that a state of the kind of `t` keeps the bounds of the
state type, if there are any. -/
structure Steady (P : Nat → Program) (t : Script) (next : Nat) (invs : List Nat) : Prop where
  funcs : ∀ N, (P N).prog.funcs = fills N t.fs
  acts : ∀ N, (P N).prog.acts = fillAs N t.ts
  next : ∀ N, (P N).next = next
  invariants : ∀ N, (P N).invariants = invs
  deadlock : ∀ N, (P N).deadlock = t.stuck
  terminal : ∀ N, (P N).terminal = none
  ranged : ∀ N, 0 < N → ∀ v, Is N t.S v → Ranged (P N) v

theorem Uniform.steady {P : Nat → Program} {t : Script} {next : Nat} {invs : List Nat} (U : Uniform P t.fs t.ts next invs t.stuck)
    (plain : ∀ N, (P N).bounded = false) : Steady P t next invs where
  funcs := U.funcs
  acts := U.acts
  next := U.next
  invariants := U.invariants
  deadlock := U.deadlock
  terminal := U.terminal
  ranged N _ _ _ on := by rw [plain N] at on; cases on

/-- A state of the kind of `t` on which all clauses hold. -/
def Kept (P : Nat → Program) (t : Script) (N : Nat) (v : V) : Prop := Is N t.S v ∧ ∀ e ∈ t.clauses, Holds (P N).prog N v e

/-- The step from `v` to `w` comes from a path. -/
def Walks (P : Nat → Program) (t : Script) (N : Nat) (v w : V) : Prop :=
  ∃ qs, paths t.fs t.ts t.S fuel 0 [.state] t.next = some qs ∧ ∃ q ∈ qs, ∃ ν : Nat → Nat, (∀ k, ν k < N) ∧ q.Gives (P N).prog N v ν w

/-- The program starts in kept states, and from a kept state it goes on, without a failure, to kept states only. -/
theorem walk {P : Nat → Program} {t : Script} {next init : Nat} {invs : List Nat} (U : Steady P t next invs) (c : Settled t invs next init) :
    ∀ N, 0 < N → ∃ vs, run (P N).prog budget [] (.call init []) = .done vs false ∧ vs.isEmpty = false ∧ (∀ v ∈ vs, Kept P t N v) ∧
      ∀ starts v, Kept P t N v → ∃ ws, ({ P N with starts } : Program).look v = .ok (ws, none) ∧ ∀ w ∈ ws, Kept P t N w ∧ Walks P t N v w := by
  intro N pos
  obtain ⟨gs, hgs, C⟩ := c.closes
  unfold obligations at hgs
  split at hgs <;> cases hgs
  rename_i xs ys ha hb
  have Ca : Closes t.S xs := fun g m => C g (List.mem_append_left _ m)
  have Cb : Closes t.S ys := fun g m => C g (List.mem_append_right _ m)
  have T := U.funcs N
  have A := U.acts N
  have ok := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c.fine).1
  have B : ∀ k : Nat, (fun _ => 0 : Nat → Nat) k < N := fun _ => pos
  -- The first states.
  have initAt : run (P N).prog budget [] (.call init []) = run (P N).prog (budget - 1) [] (fillA N t.init) :=
    enter0 (by rw [A]; exact nth_fillAs c.init)
  obtain ⟨vs, hvs, kinds⟩ := run_done (fine_sound T A fuel ok.1 (budget - 1) [] rfl) fuel_ok
  have first : ∀ v ∈ vs, ∀ e ∈ t.clauses, Holds (P N).prog N v e := by
    intro v m
    unfold starting at ha
    split at ha <;> try cases ha
    rename_i qs g e1 e2
    obtain ⟨gs, e3, rfl⟩ := Option.map_eq_some_iff.mp ha
    have s := kinds v m
    obtain ⟨q, mq, ν, _, B', G⟩ := paths_sound (v := v) T A s fuel e1 ok.1 B rfl hvs m
    obtain ⟨hs, e4, sub⟩ := afterAll_mem e3 mq
    exact after_holds T c.fine s s B' (fun _ m => by cases m) G e4 (fun _ m => m) fun g m => Ca g (List.mem_cons_of_mem _ (sub g m))
  have some_ : vs.isEmpty = false := by
    cases vs with
    | cons => rfl
    | nil =>
      obtain ⟨v, s⟩ := full_some pos c.full
      unfold starting at ha
      split at ha <;> try cases ha
      rename_i qs g e1 e2
      obtain ⟨gs, e3, rfl⟩ := Option.map_eq_some_iff.mp ha
      exact (noStep_false (v := v) (ν := fun _ => 0) (Γ := []) T A s B (fun _ m => by cases m) e2 (Ca g List.mem_cons_self) rfl hvs).elim
  refine ⟨vs, by rw [initAt]; exact hvs, some_, fun v m => ⟨kinds v m, first v m⟩, ?_⟩
  -- The steps.
  have nextAt : ∀ v, (P N).transition v = run (P N).prog (budget - 1) [v] (fillA N t.next) := fun v => by
    unfold Program.transition
    rw [U.next]
    exact enterA (by rw [A]; exact nth_fillAs c.next)
  rintro starts v ⟨s, hold⟩
  obtain ⟨ws, hws, kinds⟩ := run_done (fine_sound T A fuel ok.2 (budget - 1) [v] ⟨v, [], rfl, s, rfl⟩) fuel_ok
  unfold stepping at hb
  split at hb <;> try cases hb
  rename_i pre e0
  split at hb <;> try cases hb
  rename_i qs g e1 e2
  obtain ⟨gs, e3, rfl⟩ := Option.map_eq_some_iff.mp hb
  have D : Dens (P N).prog N v 0 (fun _ => 0) [.state] [v] := ⟨v, [], rfl, rfl, rfl⟩
  have moves : ((P N).deadlock && ws.isEmpty) = false := by
    rw [U.deadlock]
    cases st : t.stuck with
    | false => rfl
    | true =>
      cases ws with
      | cons => rfl
      | nil =>
        rw [st] at e2
        obtain ⟨g', e4, rfl⟩ := Option.map_eq_some_iff.mp e2
        exact (noStep_false T A s B (before_holds T s B e0 hold) e4 (Cb g' (List.mem_append_left _ List.mem_cons_self)) D hws).elim
  refine ⟨ws, look_nice (p := { P N with starts }) (U.ranged N pos v s) (U.terminal N) moves ?_ ?_, fun w m => ?_⟩
  · change nice (P N).prog (P N).invariants v = true
    rw [U.invariants]
    unfold nice
    refine List.all_eq_true.mpr fun i m => ?_
    obtain ⟨more, e⟩ := c.declared
    obtain ⟨bs, e4, e5⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨b, e6, m⟩ := bodies_mem e4 m
    have h := hold b (by rw [← e5]; exact List.mem_append_left _ m)
    rw [enter (by rw [T]; exact nth_fills e6), show eval (P N).prog (budget - 1) [v] (fill N b) = _ from h]
  · change (P N).transition v = _
    rw [nextAt]
    exact hws
  · have fine := ok.2
    obtain ⟨q, mq, ν, _, B', G⟩ := paths_sound T A s fuel e1 fine B D hws m
    obtain ⟨hs, e4, sub⟩ := afterAll_mem e3 mq
    exact ⟨⟨kinds w m, after_holds T c.fine s (kinds w m) B' (before_holds T s B' e0 hold) G e4 (fun _ m => m) fun g m =>
      Cb g (List.mem_append_right _ (sub g m))⟩, qs, e1, q, mq, ν, B', G⟩

theorem safe_symbolic {P : Nat → Program} {K : Nat → List Constraint} {t : Script} {next init : Nat} {invs : List Nat}
    (U : Uniform P t.fs t.ts next invs t.stuck) (plain : ∀ N, (P N).bounded = false)
    (free : ∀ N, K N = []) (c : Settled t invs next init) :
    ∀ N, 0 < N → SafeAt P K init N := by
  intro N pos
  obtain ⟨vs, starts, some_, first, go⟩ := walk (U.steady plain) c N pos
  refine ⟨vs, starts, some_, ?_⟩
  unfold Context.Safe
  simp only [free]
  refine inductionSafe (Kept P t N) (fun v h => first v (mem_compact.mp h)) fun v k => ?_
  obtain ⟨ws, look, all⟩ := go (compact vs) v k
  exact ⟨ws, look, fun w m => (all w m).1⟩

end F0.V11.Family
