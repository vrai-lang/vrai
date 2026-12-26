import FamilyInduct
import CountRead
import V11BehaviorAgree

/-!
# Numbers as elements, the bounds of the state, and steps

`FamilyInduct` proves a program safe for every number of elements, whatever the elements are, as long as they are in order. This file has what a
constant needs beside that:

- the elements `lo, lo + 1, ...` (`numElems`);
- the range check. `fits` compares the kind of the state with the state type and the table `defs` of the program, in which the range that
  varies has a mark. A range with other ends fits no kind. `fits_within` says that a value of a kind that fits passes the check;
- the step properties. The reader compiles them into a second program. `Fuller` says that this one has all functions of the first, so a
  value that the first program gives is one that the second gives too, and `stepGoals` lists for each path and property that the property
  does not fail on the two states.

If all goals have certificates, every number of elements is safe, steps included (`safe_steps`).
-/

namespace F0.V11.Count
open Surface hiding Path
open F0.V11.Family
open SourceSem (Gap Res)

/-! ## Numbers as elements -/

theorem numbers_order {lo : Int} (i j : Nat) : V.cmp (.int (lo + Int.ofNat i)) (.int (lo + Int.ofNat j)) = ncmp i j := by
  have ofNat : ∀ k : Nat, Int.ofNat k = (k : Int) := fun _ => rfl
  change icmp _ _ = _
  rw [ofNat, ofNat]
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · rw [ncmp_lt.mpr h, icmp_lt (by omega)]
  · rw [ncmp_eq.mpr rfl, icmp_eq rfl]
  · rw [← ncmp_swap, ncmp_lt.mpr h, icmp_gt (by omega)]
    rfl

/-- The integers from `lo` up. This is no instance, so a statement about them names them. -/
@[reducible] def numElems (lo : Int) : Elems := ⟨fun i => .int (lo + Int.ofNat i), numbers_order⟩

/-! ## The range check -/

/-- The mark of the range that varies. There is no such type, so no program holds it. -/
@[match_pattern] abbrev everyNumber : Ty := .float 0

mutual
/-- The type with the range `r` for the mark. -/
def fillTy (r : Ty) : Ty → Ty
  | everyNumber => r
  | .opt t => .opt (fillTy r t)
  | .res a b => .res (fillTy r a) (fillTy r b)
  | .tuple ts => .tuple (fillTys r ts)
  | .set t => .set (fillTy r t)
  | .seq t => .seq (fillTy r t)
  | .map k v => .map (fillTy r k) (fillTy r v)
  | t => t
def fillTys (r : Ty) : List Ty → List Ty
  | [] => []
  | t :: ts => fillTy r t :: fillTys r ts
end

def fillDefs (r : Ty) : Defs → Defs
  | [] => []
  | d :: ds => d.map (fillTys r) :: fillDefs r ds

def fitsAll (f : Ty → Kd → Bool) : List Ty → List Kd → Bool
  | [], [] => true
  | t :: ts, k :: ks => f t k && fitsAll f ts ks
  | _, _ => false

/-- Does every value of the kind keep the bounds of the type? The reader writes `never` in `defs` for a type without bounds. -/
def fits (ds : Defs) : Nat → Ty → Kd → Bool
  | 0, _, _ => false
  | n + 1, t, k => match t, k with
    | .never, _ => true
    | everyNumber, .name => true
    | .bool, .bool => true
    | .data d, .enum c => match nth ds d with
      | some rows => Nat.ble c rows.length && rows.all (·.isEmpty)
      | none => false
    | .data d, .struct ks => match nth ds d with
      | some (row :: _) => fitsAll (fits ds n) row ks
      | _ => false
    | .map everyNumber t, .map k => fits ds n t k
    | _, _ => false

theorem allOk_all {α} {f : α → Res Bool} : ∀ {xs}, (∀ x ∈ xs, f x = .ok true) → allOk f xs = .ok true
  | [], _ => rfl
  | x :: xs, h => by
    unfold allOk
    rw [h x List.mem_cons_self]
    exact allOk_all fun y m => h y (List.mem_cons_of_mem _ m)

theorem nth_fillDefs {r} : ∀ {ds : Defs} {d rows}, nth ds d = some rows → nth (fillDefs r ds) d = some (rows.map (fillTys r))
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: ds, d + 1, _, h => nth_fillDefs (ds := ds) (d := d) h

theorem fillTys_length {r} : ∀ {ts : List Ty}, (fillTys r ts).length = ts.length
  | [] => rfl
  | _ :: ts => congrArg (· + 1) (fillTys_length (ts := ts))

theorem nth_blank {r} : ∀ {rows : List (List Ty)} {t}, rows.all (·.isEmpty) = true → t < rows.length → nth (rows.map (fillTys r)) t = some []
  | [], _, _, l => by cases l
  | x :: rows, t, h, l => by
    have h := Bool.and_eq_true_iff.mp h
    cases t with
    | zero => cases List.isEmpty_iff.mp h.1; rfl
    | succ t => exact nth_blank (rows := rows) h.2 (Nat.lt_of_succ_lt_succ l)

section
variable {lo top : Int} {N : Nat} {ds : Defs}

theorem isAll_length [Elems] : ∀ {ks vs}, IsAll N ks vs → vs.length = ks.length
  | [], _, h => by cases h; rfl
  | _ :: ks, _, h => by
    obtain ⟨v, ws, rfl, _, h⟩ := h
    exact congrArg (· + 1) (isAll_length (ks := ks) h)

theorem fitsAll_length {f : Ty → Kd → Bool} : ∀ {ts ks}, fitsAll f ts ks = true → ts.length = ks.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: ts, _ :: ks, h => congrArg (· + 1) (fitsAll_length (ts := ts) (ks := ks) (Bool.and_eq_true_iff.mp h).2)

theorem fitsAll_within [Elems] {f : Ty → Kd → Bool} {g : Ty → V → Res Bool} {r : Ty}
    (h : ∀ t k v, f t k = true → Is N k v → g (fillTy r t) v = .ok true) :
    ∀ {ts ks vs}, fitsAll f ts ks = true → IsAll N ks vs → ∀ x ∈ (fillTys r ts).zip vs, g x.1 x.2 = .ok true
  | [], _, _, _, _, x, m => by cases m
  | _ :: _, [], _, a, _, _, _ => by cases a
  | t :: ts, k :: ks, _, a, i, x, m => by
    obtain ⟨v, ws, rfl, i, j⟩ := i
    have a := Bool.and_eq_true_iff.mp a
    rcases List.mem_cons.mp m with rfl | m
    · exact h t k v a.1 i
    · exact fitsAll_within h a.2 j x m

theorem ile_yes {a b : Int} (h : a ≤ b) : ile a b = true := by
  unfold ile
  rcases Int.lt_or_eq_of_le h with h | h
  · rw [icmp_lt h]
  · rw [icmp_eq h]

theorem fits_within (ends : lo + N = top + 1) : ∀ {n t k v}, fits ds n t k = true → @Is (numElems lo) N k v → ∀ m, 2 * n ≤ m →
    within (fillDefs (.range lo top) ds) m (fillTy (.range lo top) t) v = .ok true
  | 0, _, _, _, h, _, _, _ => by cases h
  | n + 1, t, k, v, h, i, m, le => by
    obtain ⟨m, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    letI := numElems lo
    have number : ∀ {j : Nat} {i : Nat}, i < N → within (fillDefs (.range lo top) ds) (j + 1) (.range lo top) (atomV i) = .ok true := fun {j i} l => by
      have ofNat : Int.ofNat i = (i : Int) := rfl
      change Res.ok (ile lo (lo + Int.ofNat i) && ile (lo + Int.ofNat i) top) = _
      rw [ofNat, ile_yes (by omega), ile_yes (by omega)]
      rfl
    unfold fits at h
    split at h
    · rfl
    · obtain ⟨i, l, rfl⟩ := i
      exact number l
    · obtain ⟨b, rfl⟩ := i
      rfl
    · rename_i d c
      split at h <;> try cases h
      rename_i rows e
      have h := Bool.and_eq_true_iff.mp h
      obtain ⟨t, l, rfl⟩ := i
      have row := nth_blank (r := .range lo top) h.2 (Nat.lt_of_lt_of_le l (Nat.ble_eq.mp h.1))
      simp only [fillTy, within, nth_fillDefs e, Option.bind, row]
      rfl
    · rename_i d ks
      split at h <;> try cases h
      rename_i row more e
      obtain ⟨vs, rfl, all⟩ := i
      have same : Nat.beq (fillTys (.range lo top) row).length vs.length = true := by
        rw [fillTys_length, isAll_length all, fitsAll_length h]
        exact Nat.beq_refl _
      simp only [fillTy, within, nth_fillDefs e, Option.bind, List.map_cons, nth, same, ite_true]
      exact allOk_all (fitsAll_within (g := within (fillDefs (.range lo top) ds) (m + 1))
        (fun t k v h i => fits_within ends h i (m + 1) (by omega)) h all)
    · rename_i t k
      obtain ⟨g, rfl, all⟩ := i
      cases n with
      | zero => cases h
      | succ n =>
      obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
      refine allOk_all fun x mx => ?_
      obtain ⟨i, mi, rfl⟩ := List.mem_map.mp mx
      have l := List.mem_range.mp mi
      change allOk (fun x : Ty × V => within _ (m + 1) x.1 x.2) [(.range lo top, atomV i), (fillTy _ t, g i)] = _
      refine allOk_all fun x mx => ?_
      rcases List.mem_cons.mp mx with rfl | mx
      · exact number l
      · cases List.mem_singleton.mp mx
        exact fits_within ends h (all i l) (m + 1) (by omega)
    · cases h
end

/-! ## A program with more functions -/

/-- `q` has each function of `p` that `p` has the code of, the same actions and the same table of types. -/
structure Fuller (p q : Prog) : Prop where
  funcs : ∀ {i b}, nth p.funcs i = some b → b = .unused ∨ nth q.funcs i = some b
  acts : p.acts = q.acts
  defs : p.defs = q.defs

/-- What the first program gives, the second gives too. -/
theorem fuller_below {p q : Prog} (l : Fuller p q) : ∀ {n m}, n ≤ m → (interp p n).Below (interp q m)
  | 0, _, _ => ⟨fun _ _ => .inl ⟨_, rfl⟩, fun _ _ => .inl ⟨_, rfl⟩⟩
  | n + 1, m + 1, le => by
    have ih := fuller_below l (Nat.le_of_succ_le_succ le)
    have own : p.Longer p := ⟨id, id, rfl⟩
    have blank : ∀ env, ∃ g, (interp p n).ev env .unused = .gap g := fun env => by cases n <;> exact ⟨_, rfl⟩
    refine ⟨fun env e => ?_, fun env a => ?_⟩
    · by_cases call : ∃ f es, e = .call f es
      · obtain ⟨f, es, rfl⟩ := call
        refine (evals_below (ih.ev env) es).bind fun vs => ?_
        cases at_ : nth p.funcs f with
        | none => exact .inl ⟨_, rfl⟩
        | some b =>
          rcases l.funcs at_ with rfl | same
          · exact .inl (blank _)
          · simp only [same]
            exact ih.ev _ b
      · have same : evalStep p (interp q m) env e = evalStep q (interp q m) env e := by
          cases e with
          | call f es => exact absurd ⟨f, es, rfl⟩ call
          | store t e => simp only [evalStep, evStore, l.defs]
          | _ => rfl
        exact (evalStep_below own ih env e : BelowR (evalStep p _ env e) _).elim .inl fun k => .inr (k.trans same)
    · have same : runStep p (interp q m) env a = runStep q (interp q m) env a := by
        cases a with
        | call f es => simp only [runStep, rnCall, l.acts]
        | _ => rfl
      exact (runStep_below own ih env a : BelowN (runStep p _ env a) _).elim .inl fun k => .inr (k.trans same)

theorem fuller_eval {p q : Prog} (l : Fuller p q) {n env e v} (h : eval p n env e = .ok v) : eval q n env e = .ok v := by
  rcases (fuller_below l (Nat.le_refl n)).ev env e with ⟨g, k⟩ | k
  · cases h.symm.trans k
  · exact k.symm.trans h

theorem fuller_run {p q : Prog} (l : Fuller p q) {n env a ws f} (h : run p n env a = .done ws f) : run q n env a = .done ws f := by
  rcases (fuller_below l (Nat.le_refl n)).rn env a with ⟨g, k⟩ | k
  · cases h.symm.trans k
  · exact k.symm.trans h

/-- The same of two texts, one function after the other. -/
def Grown : List Core → List Core → Prop
  | [], _ => True
  | a :: xs, b :: ys => (a = .unused ∨ a = b) ∧ Grown xs ys
  | _ :: _, [] => False

section
variable [Elems]

theorem grown_nth {N} : ∀ {xs ys : List Core}, Grown xs ys → ∀ {i b}, nth (fills N xs) i = some b → b = .unused ∨ nth (fills N ys) i = some b
  | [], _, _, _, _, e => by cases e
  | _ :: _, [], h, _, _, _ => h.elim
  | a :: xs, b :: ys, h, i, _, e => by
    cases i with
    | zero =>
      cases e
      rcases h.1 with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    | succ i => exact grown_nth (xs := xs) (ys := ys) h.2 (i := i) e

mutual
theorem den_fuller {p q : Prog} (l : Fuller p q) {N v d ν} : ∀ {c : Cl} {x}, Den p N v d ν c x → Den q N v d ν c x
  | .state, _, h => h
  | .name _, _, h => h
  | .clo Γ _ _, _, ⟨k, env, r, e, i⟩ => ⟨k, env, dens_fuller l (Γ := Γ) r, fuller_eval l e, i⟩
theorem dens_fuller {p q : Prog} (l : Fuller p q) {N v d ν} : ∀ {Γ : List Cl} {env}, Dens p N v d ν Γ env → Dens q N v d ν Γ env
  | [], _, h => h
  | c :: Γ, _, ⟨x, xs, e, a, b⟩ => ⟨x, xs, e, den_fuller l (c := c) a, dens_fuller l (Γ := Γ) b⟩
end

/-! ## Goals about a step -/

/-- One goal for each property: that it fails on the state before the path and the one after it. `qs` has the functions of the second program. -/
def across (t : Script) (qs : List Core) (pre : List Hyp) (q : Path) : List Core → Option (List Family.Goal)
  | [] => some []
  | e :: es => match guard qs t.S fuel q.names [q.post, .state] e false, across t qs pre q es with
    | some f, some gs => some (⟨max 1 q.names, pre ++ (q.hyps.flatMap fun h => Family.flat h.names h.form) ++ Family.flat (own q.names) f⟩ :: gs)
    | _, _ => none

def acrossAll (t : Script) (qs : List Core) (pre : List Hyp) (es : List Core) : List Path → Option (List Family.Goal)
  | [] => some []
  | q :: rest => match across t qs pre q es, acrossAll t qs pre es rest with
    | some gs, some hs => some (gs ++ hs)
    | _, _ => none

/-- The goals about steps, for the bodies `es` of the step properties. -/
def stepGoals (t : Script) (qs es : List Core) : Option (List Family.Goal) := match before t t.clauses, paths t.fs t.ts t.S fuel 0 [.state] t.next with
  | some pre, some ps => acrossAll t qs pre es ps
  | _, _ => none

/-- No property has a fault or a gap on two states of the kind. -/
def stepsFine (t : Script) (qs es : List Core) : Bool := es.all fun e => match kd qs fuel [t.S, t.S] e with
  | some .bool => true
  | _ => false

omit [Elems] in
theorem acrossAll_mem {t : Script} {qs : List Core} {pre : List Hyp} {es : List Core} {q} : ∀ {ps gs}, acrossAll t qs pre es ps = some gs → q ∈ ps →
    ∃ hs, across t qs pre q es = some hs ∧ ∀ g ∈ hs, g ∈ gs
  | [], _, _, m => by cases m
  | r :: ps, _, h, m => by
    unfold acrossAll at h
    split at h <;> cases h
    rename_i e1 e2
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_, e1, fun g m => List.mem_append_left _ m⟩
    · obtain ⟨hs, e, k⟩ := acrossAll_mem e2 m
      exact ⟨hs, e, fun g m => List.mem_append_right _ (k g m)⟩

/-- After a path each property holds of the two states. -/
theorem across_holds {p q : Prog} {t : Script} {qs : List Core} {N : Nat} {v w : V} (T : q.funcs = fills N qs) (l : Fuller p q)
    {all : List Core} (fine : stepsFine t qs all = true) (s : Is N t.S v) (sw : Is N t.S w) {ν : Nat → Nat} (B : ∀ k, ν k < N)
    {pre : List Hyp} (P : ∀ h ∈ pre, h.holds N v ν) {r : Path} (G : r.Gives p N v ν w) :
    ∀ {es gs}, across t qs pre r es = some gs → (∀ e ∈ es, e ∈ all) → Closes t.S gs →
      ∀ e ∈ es, eval q (budget - 1) [w, v] (fill N e) = .ok (.bool true)
  | [], _, _, _, _, _, m => by cases m
  | e :: es, _, h, sub, C, x, m => by
    unfold across at h
    split at h <;> cases h
    rename_i e1 e2
    rcases List.mem_cons.mp m with rfl | m
    · have known := List.all_eq_true.mp fine x (sub x List.mem_cons_self)
      split at known <;> try cases known
      rename_i k
      have value := kd_sound T fuel k (budget - 1) [w, v] ⟨w, [v], rfl, sw, v, [], rfl, s, rfl⟩
      cases E : eval q (budget - 1) [w, v] (fill N x) with
      | ok y =>
        rw [E] at value
        obtain ⟨b, rfl⟩ := value
        cases b with
        | true => rfl
        | false =>
          obtain ⟨c, close⟩ := C _ List.mem_cons_self
          have D : Dens q N v r.names ν [r.post, .state] [w, v] := ⟨w, [v], rfl, den_fuller l G.2, v, [], rfl, rfl, rfl⟩
          obtain ⟨u, hf⟩ := guard_holds T s e1 B D E
          refine (Goal.false close s B ?_).elim
          refine both_hold (both_hold P fun x m => ?_) (own_flat u hf)
          obtain ⟨h, m, i⟩ := List.mem_flatMap.mp m
          exact flat_holds (G.1 h m) x i
      | _ =>
        rw [E] at value
        exact absurd fuel_ok value
    · exact across_holds T l fine s sw B P G e2 (fun e m => sub e (List.mem_cons_of_mem _ m)) (fun g m => C g (List.mem_cons_of_mem _ m)) x m
end

theorem enter2 {p : Prog} {i v w b} (h : nth p.funcs i = some b) :
    eval p budget [] (.call i [.lit v, .lit w]) = eval p (budget - 1) [w, v] b := by
  change evCall p (interp p (budget - 1)).ev [] i [.lit v, .lit w] = _
  simp only [evCall, h]
  rfl

theorem scan_holds {p : Program} {e : Edge} : ∀ {ks}, (∀ k ∈ ks, p.holds k.pred [e.source, e.target] = .ok true) → p.scan e ks = .ok none
  | [], _ => rfl
  | k :: ks, h => by
    unfold Program.scan
    rw [scan_holds fun j m => h j (List.mem_cons_of_mem _ m), h k List.mem_cons_self]

theorem edges_of {p : Program} {v w ws f} (h : p.look v = .ok (ws, f)) (m : w ∈ p.edges v) : w ∈ ws := by
  unfold Program.edges at m
  rw [h] at m
  exact mem_dedup.mp m

/-! ## Safe for every number, steps included -/

/-- What the reader made of the model, as text. The programs have `N` elements `lo, lo + 1, ...` for the number `N`, and `top N` is the last. -/
structure Written (S : Int → StepContext) (t : Script) (qs : List Core) (ds : Defs) (state : Ty) (lo : Int) (top : Nat → Int) (next : Nat)
    (invs : List Nat) (props : List StepProperty) : Prop where
  funcs : ∀ N, (S (Int.ofNat N)).context.base.prog.funcs = @fills (numElems lo) N t.fs
  acts : ∀ N, (S (Int.ofNat N)).context.base.prog.acts = @fillAs (numElems lo) N t.ts
  defs : ∀ N, (S (Int.ofNat N)).context.base.prog.defs = fillDefs (.range lo (top N)) ds
  state : ∀ N, (S (Int.ofNat N)).context.base.state = fillTy (.range lo (top N)) state
  next : ∀ N, (S (Int.ofNat N)).context.base.next = next
  invariants : ∀ N, (S (Int.ofNat N)).context.base.invariants = invs
  deadlock : ∀ N, (S (Int.ofNat N)).context.base.deadlock = t.stuck
  terminal : ∀ N, (S (Int.ofNat N)).context.base.terminal = none
  free : ∀ N, (S (Int.ofNat N)).context.constraints = []
  funcs' : ∀ N, (S (Int.ofNat N)).table.prog.funcs = @fills (numElems lo) N qs
  acts' : ∀ N, (S (Int.ofNat N)).table.prog.acts = (S (Int.ofNat N)).context.base.prog.acts
  defs' : ∀ N, (S (Int.ofNat N)).table.prog.defs = (S (Int.ofNat N)).context.base.prog.defs
  props : ∀ N, (S (Int.ofNat N)).properties = props
  ends : ∀ N : Nat, lo + N = top N + 1

/-- What the kernel checks of the text beside `Settled`. -/
structure Stepping (t : Script) (qs : List Core) (ds : Defs) (state : Ty) (props : List StepProperty) : Prop where
  fits : fits ds 64 state t.S = true
  grown : Grown t.fs qs
  goals : ∃ es, bodies qs (props.map (·.pred)) = some es ∧ stepsFine t qs es = true ∧ ∃ gs, stepGoals t qs es = some gs ∧ Closes t.S gs

theorem settled_of {t : Script} {next init : Nat} {invs : List Nat} {gs : List Family.Goal} (next_ : nth t.ts next = some t.next)
    (init_ : nth t.ts init = some t.init) (declared : bodies t.fs invs = some t.clauses) (full : t.S.full = true) (fine : t.fine = true)
    (goals : obligations t = some gs) (closes : Closes t.S gs) : Settled t invs next init :=
  ⟨next_, init_, ⟨[], by rw [declared]; exact congrArg some (List.append_nil _)⟩, full, fine, gs, goals, closes⟩

theorem stepping_of {t : Script} {qs es : List Core} {ds : Defs} {state : Ty} {props : List StepProperty} {gs : List Family.Goal}
    (fits_ : fits ds 64 state t.S = true) (grown : Grown t.fs qs) (named : bodies qs (props.map (·.pred)) = some es)
    (fine : stepsFine t qs es = true) (goals : stepGoals t qs es = some gs) (closes : Closes t.S gs) : Stepping t qs ds state props :=
  ⟨fits_, grown, es, named, fine, gs, goals, closes⟩

theorem safe_steps {S : Int → StepContext} {t : Script} {qs : List Core} {ds : Defs} {state : Ty} {lo : Int} {top : Nat → Int} {next init : Nat}
    {invs : List Nat} {props : List StepProperty} (W : Written S t qs ds state lo top next invs props) (c : Settled t invs next init)
    (k : Stepping t qs ds state props) : ∀ N : Nat, 0 < N → SafeFor S init (Int.ofNat N) := by
  intro N pos
  letI := numElems lo
  have U : Steady (fun N => (S (Int.ofNat N)).context.base) t next invs := {
    funcs := W.funcs, acts := W.acts, next := W.next, invariants := W.invariants, deadlock := W.deadlock, terminal := W.terminal
    ranged := fun N _ v i _ => by
      rw [W.defs, W.state]
      exact fits_within (W.ends N) k.fits i typeDepth (by decide) }
  have full : Fuller (S (Int.ofNat N)).context.base.prog (S (Int.ofNat N)).table.prog := {
    funcs := fun h => by
      rw [W.funcs] at h
      rw [W.funcs']
      exact grown_nth k.grown h
    acts := (W.acts' N).symm, defs := (W.defs' N).symm }
  obtain ⟨vs, starts, some_, first, go⟩ := walk U c N pos
  cases vs with
  | nil => cases some_
  | cons v vs =>
  refine ⟨v, vs, v, vs, starts, fuller_run full starts, ?_, ?_⟩
  · unfold Context.Safe
    simp only [started, W.free]
    refine inductionSafe (Kept _ t N) (fun v h => first v (mem_compact.mp h)) fun x h => ?_
    obtain ⟨ws, look, all⟩ := go (compact (v :: vs)) x h
    exact ⟨ws, look, fun w m => (all w m).1⟩
  have kept : ∀ x, (started (S (Int.ofNat N)) (compact (v :: vs)) (compact (v :: vs))).context.Within x →
      Kept (fun N => (S (Int.ofNat N)).context.base) t N x := fun x h => by
    induction h with
    | start m _ => exact first _ (mem_compact.mp m)
    | step _ m _ ih =>
      obtain ⟨ws, look, all⟩ := go (compact (v :: vs)) _ ih
      exact (all _ (edges_of look m)).1
  refine StepContext.holds_within _ kept fun x h w m => ?_
  obtain ⟨ws, look, all⟩ := go (compact (v :: vs)) x h
  have m := edges_of look m
  obtain ⟨h', ps, e1, q, mq, ν, B, G⟩ := all w m
  obtain ⟨es, named, fine, gs, e2, C⟩ := k.goals
  unfold stepGoals at e2
  split at e2 <;> try cases e2
  rename_i pre ps' e0 e3
  cases e1.symm.trans e3
  obtain ⟨hs, e4, sub⟩ := acrossAll_mem e2 mq
  have hold := across_holds (W.funcs' N) full fine h.1 h'.1 B (before_holds (W.funcs N) h.1 B e0 h.2) G e4 (fun _ m => m)
    fun g m => C g (sub g m)
  unfold StepContext.judge
  split
  · rfl
  refine (scan_starts _).trans (scan_holds fun j mj => ?_)
  have mj : j ∈ props := by rw [← W.props N]; exact mj
  obtain ⟨b, e5, mb⟩ := bodies_mem named (List.mem_map.mpr ⟨j, mj, rfl⟩)
  unfold Program.holds
  have := hold b mb
  rw [← enter2 (by rw [W.funcs' N]; exact nth_fills e5)] at this
  rw [show eval (S (Int.ofNat N)).table.prog budget [] (.call j.pred ([x, w].map .lit)) = _ from this]

/-- From every number to the numbers of a domain. -/
theorem safe_domain {S : Int → StepContext} {init : Nat} {lo hi : Int} (pos : 1 ≤ lo) (h : ∀ N : Nat, 0 < N → SafeFor S init (Int.ofNat N)) :
    ∀ n, lo ≤ n → n ≤ hi → SafeFor S init n := by
  intro n low _
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_trans (by decide) (Int.le_trans pos low))
  exact h N (by have := Int.le_trans pos low; omega)

end F0.V11.Count
