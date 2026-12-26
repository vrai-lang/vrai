import NumberType
import SymInduct

/-!
# The number as a part of the state

`wrapped l` is an ordinary model that no source has. A state of it is a pair of the number and a state of the source, and
its step leaves the number alone. So the checkers of `v11_sym` follow it as they follow any model, with the number as one
more unknown integer.

`look_drops` carries what they find back: whatever is seen of a pair is what the source's program for that number shows of
the state. This holds for failures as it does for safety.
-/

namespace F0.V11.Number
open SourceSem (Res Gap Failure Pred)
open F0.V11.Sym (More MoreRun)

/-- The types of a program in which some range ends at the number. -/
structure Typing where
  /-- The definitions of the source for each number. -/
  defs : Int → Defs
  depth : Nat
  /-- The state type with the number left open. -/
  fits : Fits

/-- One program for all values of the number, apart from the starts. -/
structure Lifted where
  /-- With lifted functions and actions. The places are those of the source. -/
  base : Program
  ar : Arity
  init : Nat
  /-- The assumptions, in the order of the source. -/
  asms : List Nat
  /-- Nothing, if no type depends on the number. -/
  types : Option Typing := none

def Lifted.retyped (l : Lifted) (n : Int) (p : Prog) : Prog := match l.types with
  | some t => { p with defs := t.defs n }
  | none => p

/-- The program for one value. -/
def Lifted.at (l : Lifted) (n : Int) : Option Program :=
  (dropProg n l.ar l.base.prog).map fun p => { l.base with prog := l.retyped n p }

/-- What is written for the state type is that type for the number. -/
def Lifted.typed (l : Lifted) (n : Int) : Prop := match l.types with
  | some t => Nat.ble t.depth typeDepth = true ∧ t.fits.like n (t.defs n) t.depth l.base.state
  | none => True

def takes (xs : List Nat) (k i : Nat) : Bool := match nth xs i with
  | some d => Nat.beq d k
  | none => false

theorem takes_iff {xs k i} (h : takes xs k i = true) : nth xs i = some k := by
  unfold takes at h
  split at h
  · rename_i e; rw [e, Nat.eq_of_beq_eq_true h]
  · cases h

/-- The entry points take what the loader and the search give them. -/
def Lifted.shaped (l : Lifted) : Bool :=
  let one := fun i => takes l.ar.funcs 1 i && Nat.blt i l.base.prog.funcs.length
  takes l.ar.acts 1 l.base.next && (takes l.ar.acts 0 l.init && (l.base.invariants.all one &&
    (l.base.terminal.all one && (l.asms.all (takes l.ar.funcs 0) && (l.types.isNone || l.base.bounded)))))

/-! ## The model over pairs -/

def pair (n : Int) (v : V) : V := .con 0 [.int n, v]

def number : Core := .op (.proj 0) [.var 0]
def rest : Core := .op (.proj 1) [.var 0]

/-- A predicate of the source, asked of a pair. -/
def asks (i : Nat) : Core := .call i [number, rest]
def steps (next : Nat) : Act := .bind (.call next [number, rest]) (.ret (.con 0 [.op (.proj 0) [.var 1], .var 0]))
def begins (init : Nat) : Act := .bind (.call init [.var 0]) (.ret (.con 0 [.var 1, .var 0]))

/-- With `more` functions about pairs after those of the source. -/
def pairedProg (p : Prog) (next init : Nat) (more : List Core) : Prog :=
  ⟨p.funcs ++ ((List.range p.funcs.length).map asks ++ more), p.acts ++ [steps next, begins init], p.defs⟩

/-- The range check of a pair: the state has its type for the number. -/
def ranged (k : Nat) (f : Fits) : Core := .let_ number (.let_ (.op (.proj 1) [.var 1]) (f.core k 1))

def Lifted.more (l : Lifted) : List Core := match l.types with
  | some t => [ranged t.depth t.fits]
  | none => []

def Lifted.wrapped (l : Lifted) : Context where
  constraints := []
  base :=
    let k := l.base.prog.funcs.length
    { scope := l.base.scope
      prog := pairedProg l.base.prog l.base.next l.init l.more
      next := l.base.prog.acts.length
      -- The range check is the first thing asked, here as in the source.
      invariants := (if l.types.isSome then [k + k] else []) ++ l.base.invariants.map (k + ·)
      state := .tuple [.int, l.base.state]
      bounded := l.base.bounded && l.types.isNone
      deadlock := l.base.deadlock
      terminal := l.base.terminal.map (k + ·)
      starts := [] }

/-- The action that starts a pair, given the number. -/
def Lifted.start (l : Lifted) : Nat := l.base.prog.acts.length + 1

theorem nth_append {α} {ys : List α} : ∀ {xs : List α} {i x}, nth xs i = some x → nth (xs ++ ys) i = some x
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => h
  | _ :: xs, i + 1, _, h => nth_append (xs := xs) (i := i) h

theorem nth_after {α} {ys : List α} {i} : ∀ {xs : List α}, nth (xs ++ ys) (xs.length + i) = nth ys i
  | [] => by simp
  | x :: xs => by
    rw [List.length_cons, show xs.length + 1 + i = (xs.length + i) + 1 by omega]
    exact nth_after (xs := xs)

theorem Drops.paired {n ar l p next init more} (h : Drops n ar l p) : Drops n ar (pairedProg l next init more) p where
  funcs i d e := let ⟨b, b', k, x, y, z⟩ := h.funcs i d e; ⟨b, b', k, nth_append x, y, z⟩
  acts i d e := let ⟨b, b', k, x, y, z⟩ := h.acts i d e; ⟨b, b', k, nth_append x, y, z⟩
  defs := h.defs

theorem asks_at {p : Prog} {next init more i} (lt : i < p.funcs.length) :
    nth (pairedProg p next init more).funcs (p.funcs.length + i) = some (asks i) := by
  unfold pairedProg
  rw [nth_after]
  refine nth_append ?_
  rw [Sym.nth_get, List.getElem?_map, List.getElem?_range lt]
  rfl

theorem more_at {p : Prog} {next init more i} :
    nth (pairedProg p next init more).funcs (p.funcs.length + p.funcs.length + i) = nth more i := by
  unfold pairedProg
  rw [Nat.add_assoc, nth_after]
  have := nth_after (xs := (List.range p.funcs.length).map asks) (ys := more) (i := i)
  rwa [List.length_map, List.length_range] at this

theorem nth_lt {α} : ∀ {xs : List α} {i x}, nth xs i = some x → i < xs.length
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: xs, _ + 1, _, h => Nat.succ_lt_succ (nth_lt (xs := xs) h)

/-! ## Back to the source -/

variable {l : Lifted} {n : Int} {p : Program} {more : List Core}

theorem at_drops (h : l.at n = some p) : ∃ q, p = { l.base with prog := q } ∧
    Drops n l.ar (pairedProg l.base.prog l.base.next l.init l.more) q := by
  unfold Lifted.at at h
  obtain ⟨q, d, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨_, rfl, Drops.paired ?_⟩
  unfold Lifted.retyped
  split
  · exact (dropProg_drops d).with_defs _
  · exact dropProg_drops d

theorem at_defs (h : l.at n = some p) : p.prog.defs = match l.types with
    | some t => t.defs n
    | none => l.base.prog.defs := by
  unfold Lifted.at at h
  obtain ⟨q, d, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Lifted.retyped
  split
  · rfl
  · unfold dropProg at d
    split at d <;> cases d
    rfl

theorem evals_lits {q : Prog} {m} : ∀ {us : List V}, evals (eval q (m + 1) []) (us.map .lit) = .ok us
  | [] => rfl
  | u :: us => by rw [List.map_cons, Sym.evals_cons, evals_lits]; rfl

theorem asks_eval {w next init i m} {v : V} (lt : i < w.funcs.length) :
    eval (pairedProg w next init more) (m + 4) [] (.call (w.funcs.length + i) [.lit (pair n v)]) =
      eval (pairedProg w next init more) (m + 3) [] (.call i [.lit (.int n), .lit v]) := by
  change evCall _ (eval _ (m + 3)) [] _ [.lit (pair n v)] = _
  unfold evCall
  rw [show evals (eval (pairedProg w next init more) (m + 3) []) [.lit (pair n v)] = .ok [pair n v] from
    evals_lits (us := [pair n v])]
  simp only [Res.bind, asks_at lt]
  rfl

/-- A predicate of a pair is that predicate of the state. -/
theorem asks_drops {q : Prog} {w : Prog} {ar next init i v r} (h : Drops n ar (pairedProg w next init more) q)
    (one : takes ar.funcs 1 i = true) (lt : i < w.funcs.length)
    (e : eval (pairedProg w next init more) budget [] (.call (w.funcs.length + i) [.lit (pair n v)]) = r)
    (some : ∀ g, r ≠ .gap g) : eval q budget [] (.call i [.lit v]) = r :=
  Sym.eval_mono (n := budget - 4 + 3) (by decide)
    (call_drops (m := budget - 4 + 1) (vs := [v]) h (takes_iff one) ((asks_eval (m := budget - 4) lt).symm.trans e) some) some

theorem within_more {defs} : ∀ {k t v}, More (within defs k t v) (within defs (k + 1) t v) := by
  have each : ∀ {α} {f g : α → Res Bool}, (∀ a, More (f a) (g a)) → ∀ {xs}, More (allOk f xs) (allOk g xs) := by
    intro α f g h xs
    induction xs with
    | nil => exact .inr rfl
    | cons x xs ih =>
      simp only [allOk]
      rcases h x with ⟨w, e⟩ | e
      · rw [e]; exact .inl ⟨w, rfl⟩
      · rw [← e]; split <;> first | exact ih | exact .rfl'
  intro k
  induction k with
  | zero => intro t v; exact .inl ⟨_, rfl⟩
  | succ k ih =>
    intro t v
    cases t <;> cases v <;> first
      | exact .rfl'
      | (simp only [within]
         first
          | exact each fun _ => ih
          | (split
             · split <;> first | exact each (fun _ => ih) | exact .rfl'
             · exact .rfl')
          | (split <;> first | exact each (fun _ => ih) | exact .rfl'))

theorem within_most {defs t v k} : ∀ {j}, k ≤ j → More (within defs k t v) (within defs j t v)
  | 0, h => by cases Nat.le_zero.mp h; exact .rfl'
  | j + 1, h => by
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · exact More.trans (within_most (Nat.le_of_lt_succ h)) within_more
    · exact .rfl'

/-- The range check of a pair is the one of its state, for the type that the number gives. -/
theorem ranged_slot {w : Prog} {next init k f t v} {defs : Defs} (small : k ≤ typeDepth) (like : f.like n defs k t) :
    More (eval (pairedProg w next init [ranged k f]) budget [] (.call (w.funcs.length + w.funcs.length) [.lit (pair n v)]))
      (truth (within defs typeDepth t v)) := by
  refine More.trans ?_ ((within_most small).bind fun _ => .rfl')
  rw [show budget = budget - 6 + 6 from rfl]
  generalize budget - 6 = m
  change More (evCall _ (eval _ (m + 5)) [] _ [.lit (pair n v)]) _
  unfold evCall
  rw [show evals (eval (pairedProg w next init [ranged k f]) (m + 5) []) [.lit (pair n v)] = .ok [pair n v] from
    evals_lits (us := [pair n v])]
  have at_ : nth (pairedProg w next init [ranged k f]).funcs (w.funcs.length + w.funcs.length) = some (ranged k f) := more_at (i := 0)
  simp only [Res.bind, at_]
  exact fits_core k f t like (m + 3) 1 [v, .int n, pair n v] v rfl rfl

theorem pair_within {defs t v} (some : ∀ g, within defs typeDepth (.tuple [.int, t]) (pair n v) ≠ .gap g) :
    within defs typeDepth t v = within defs typeDepth (.tuple [.int, t]) (pair n v) := by
  have e : within defs typeDepth (.tuple [.int, t]) (pair n v) = within defs 12031 t v := by
    rw [show typeDepth = 12031 + 1 from rfl]
    change (match within defs 12031 t v with
      | .ok true => Res.ok true
      | r => r) = _
    split
    · rename_i h; exact h.symm
    · rfl
  rw [e] at some ⊢
  rcases within_more (defs := defs) (k := 12031) (t := t) (v := v) with ⟨g, h⟩ | h
  · exact absurd h (some g)
  · exact h.symm

theorem run_call {q : Prog} {m env f args} : run q (m + 1) env (.call f args) = rnCall q (interp q m) env f args := rfl

theorem steps_run {w : Prog} {next init m} {v : V} :
    run (pairedProg w next init more) (m + 5) [] (.call w.acts.length [.lit (pair n v)]) =
      rnBind (run (pairedProg w next init more) (m + 3)) [pair n v] (.ret (.con 0 [.op (.proj 0) [.var 1], .var 0]))
        (run (pairedProg w next init more) (m + 3) [] (.call next [.lit (.int n), .lit v])) := by
  rw [run_call]
  have at_ : nth (pairedProg w next init more).acts w.acts.length = some (steps next) := by
    exact nth_after (xs := w.acts) (ys := [steps next, begins init]) (i := 0)
  unfold rnCall
  rw [show evals ((interp (pairedProg w next init more) (m + 4)).ev []) [.lit (pair n v)] = .ok [pair n v] from
    evals_lits (us := [pair n v])]
  simp only [Run.after, at_]
  rfl

theorem begins_run {w : Prog} {next init m} :
    run (pairedProg w next init more) (m + 5) [.int n] (.call (w.acts.length + 1) [.var 0]) =
      rnBind (run (pairedProg w next init more) (m + 3)) [.int n] (.ret (.con 0 [.var 1, .var 0]))
        (run (pairedProg w next init more) (m + 3) [] (.call init [.lit (.int n)])) := by
  rw [run_call]
  have at_ : nth (pairedProg w next init more).acts (w.acts.length + 1) = some (begins init) := by
    exact nth_after (xs := w.acts) (ys := [steps next, begins init]) (i := 1)
  unfold rnCall
  rw [show evals ((interp (pairedProg w next init more) (m + 4)).ev [.int n]) [.var 0] = .ok [.int n] from rfl]
  simp only [Run.after, at_]
  rfl

/-- What a run gives after each of its states got its number back. -/
theorem numbered {rn : Runner} {env b r ws f} (one : ∀ w, rn (w :: env) b = .done [pair n w] false)
    (e : rnBind rn env b r = .done ws f) : ∃ us, r = .done us f ∧ ws = us.map (pair n) := by
  cases r with
  | gap g => cases e
  | done us f' =>
    simp only [rnBind, Sym.runs_pairs one, Run.join, List.nil_append, Bool.or_false, Run.done.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨us, rfl, rfl⟩

/-- The step of a pair is the step of its state. -/
theorem steps_drops {q : Prog} {w : Prog} {ar next init v ws f} (h : Drops n ar (pairedProg w next init more) q)
    (one : takes ar.acts 1 next = true)
    (e : run (pairedProg w next init more) budget [] (.call w.acts.length [.lit (pair n v)]) = .done ws f) :
    ∃ us, run q budget [] (.call next [.lit v]) = .done us f ∧ ws = us.map (pair n) := by
  obtain ⟨us, r, m⟩ := numbered (fun _ => rfl) ((steps_run (m := budget - 5)).symm.trans e)
  exact ⟨us, Sym.run_mono (n := budget - 5 + 3) (by decide) (run_drops (m := budget - 5 + 1) (vs := [v]) h (takes_iff one) r), m⟩

/-- The start of a pair is the start of the source. -/
theorem begins_drops {q : Prog} {w : Prog} {ar next init ws f} (h : Drops n ar (pairedProg w next init more) q)
    (none_ : takes ar.acts 0 init = true)
    (e : run (pairedProg w next init more) budget [.int n] (.call (w.acts.length + 1) [.var 0]) = .done ws f) :
    ∃ us, run q budget [] (.call init []) = .done us f ∧ ws = us.map (pair n) := by
  obtain ⟨us, r, m⟩ := numbered (fun _ => rfl) ((begins_run (m := budget - 5)).symm.trans e)
  exact ⟨us, Sym.run_mono (n := budget - 5 + 3) (by decide) (run_drops (m := budget - 5 + 1) (vs := []) h (takes_iff none_) r), m⟩

theorem predOf_same {r s : Res V} (h : (∀ g, r ≠ .gap g) → s = r) (some : SourceSem.isGap (predOf r) = false) :
    predOf s = predOf r := by
  cases r with
  | gap g => cases some
  | _ => rw [h nofun]

theorem map_all {α β} {f g : α → β} {xs : List α} (h : ∀ x ∈ xs, f x = g x) : xs.map f = xs.map g :=
  List.map_congr_left h

theorem wrapped_slots {v} (plain : l.types = none) : l.wrapped.base.slots (pair n v) =
    (if l.base.bounded = true then [predOf ((within l.base.prog.defs typeDepth (.tuple [.int, l.base.state]) (pair n v)).bind
      fun b => .ok (.bool b))] else []) ++ l.base.invariants.map fun i => predOf (eval l.wrapped.base.prog budget []
        (.call (l.base.prog.funcs.length + i) [.lit (pair n v)])) := by
  unfold Program.slots
  simp only [Lifted.wrapped, plain, Option.isSome_none, Option.isNone_none, Bool.and_true, Bool.false_eq_true, ite_false,
    List.nil_append, List.map_map]
  rfl

/-- With a type that depends on the number, the range check is a function of the pair. -/
theorem typed_slots {v t} (typed : l.types = some t) : l.wrapped.base.slots (pair n v) =
    predOf (eval l.wrapped.base.prog budget [] (.call (l.base.prog.funcs.length + l.base.prog.funcs.length) [.lit (pair n v)])) ::
      l.base.invariants.map fun i => predOf (eval l.wrapped.base.prog budget []
        (.call (l.base.prog.funcs.length + i) [.lit (pair n v)])) := by
  unfold Program.slots
  simp only [Lifted.wrapped, typed, Option.isSome_some, Option.isNone_some, Bool.and_false, Bool.false_eq_true, ite_false, ite_true,
    List.nil_append, List.map_cons, List.map_map, List.cons_append]
  rfl

/-- Where a pair has a look, its state has the same one: the same failure, and the same steps without the number. -/
theorem look_drops {v ws f} (d : l.at n = some p) (ok : l.shaped = true) (ty : l.typed n)
    (e : l.wrapped.base.look (pair n v) = .ok (ws, f)) :
    ∃ us, p.look v = .ok (us, f) ∧ ws = us.map (pair n) := by
  have ds := at_defs d
  obtain ⟨q, rfl, h⟩ := at_drops d
  simp only [Lifted.shaped, Bool.and_eq_true, List.all_eq_true] at ok
  obtain ⟨next1, _, invs, term, _, sized⟩ := ok
  unfold Program.look at e
  cases ran : l.wrapped.base.transition (pair n v) with
  | gap g => rw [ran] at e; cases e
  | done vs fault =>
    obtain ⟨us, ran', rfl⟩ := steps_drops h next1 ran
    rw [ran] at e
    have gaps : ∀ x ∈ l.wrapped.base.slots (pair n v), SourceSem.isGap x = false := by
      intro x m
      cases g : SourceSem.isGap x with
      | false => rfl
      | true =>
        cases k : (l.wrapped.base.slots (pair n v)).find? SourceSem.isGap with
        | none => exact absurd g (List.find?_eq_none.mp k x m)
        | some y =>
          have := List.find?_some k
          cases y with
          | gap g => simp only [k] at e; cases e
          | verdict => cases this
    have same : ({ l.base with prog := q } : Program).slots v = l.wrapped.base.slots (pair n v) := by
      have rest : (∀ x ∈ l.base.invariants.map fun i => predOf (eval l.wrapped.base.prog budget []
          (.call (l.base.prog.funcs.length + i) [.lit (pair n v)])), SourceSem.isGap x = false) →
          (l.base.invariants.map fun i => predOf (eval q budget [] (.call i [.lit v]))) =
            l.base.invariants.map fun i => predOf (eval l.wrapped.base.prog budget []
              (.call (l.base.prog.funcs.length + i) [.lit (pair n v)])) := fun gaps => by
        refine map_all fun i m => ?_
        exact predOf_same (fun some => asks_drops h (invs i m).1 (Nat.le_of_ble_eq_true (invs i m).2) rfl some)
          (gaps _ (List.mem_map_of_mem m))
      cases types : l.types with
      | none =>
        rw [wrapped_slots types] at gaps ⊢
        change (if l.base.bounded = true then _ else _) ++ _ = _
        refine congr (congrArg _ ?_) (rest fun x m => gaps x (List.mem_append_right _ m))
        split
        · rename_i b
          have here := gaps _ (List.mem_append_left _ (by rw [ite_eq_left b]; exact List.mem_singleton_self _))
          simp only [types] at ds
          rw [ds, pair_within (n := n)]
          intro g k
          rw [k] at here
          cases here
        · rfl
      | some t =>
        rw [typed_slots types] at gaps ⊢
        simp only [Lifted.typed, types] at ty
        simp only [types, Option.isNone_some, Bool.false_or] at sized
        simp only [types] at ds
        change (if l.base.bounded = true then _ else _) ++ _ = _
        rw [ite_eq_left sized, ds, List.singleton_append]
        refine congr (congrArg _ ?_) (rest fun x m => gaps x (List.mem_cons_of_mem _ m))
        have more : l.more = [ranged t.depth t.fits] := by simp only [Lifted.more, types]
        have here := gaps _ List.mem_cons_self
        refine predOf_same (fun some => ?_) here
        rcases ranged_slot (w := l.base.prog) (next := l.base.next) (init := l.init) (v := v) (Nat.le_of_ble_eq_true ty.1) ty.2 with
          ⟨g, e⟩ | e
        · refine absurd ?_ (some g)
          simp only [Lifted.wrapped, more]
          exact e
        · simp only [Lifted.wrapped, more]
          exact e.symm
    have none_ : (l.wrapped.base.slots (pair n v)).find? SourceSem.isGap = none :=
      List.find?_eq_none.mpr fun x m => by simp [gaps x m]
    have empty : (us.map (pair n)).isEmpty = us.isEmpty := by cases us <;> rfl
    have ran'' : ({ l.base with prog := q } : Program).transition v = .done us fault := ran'
    have deadlock : l.wrapped.base.deadlock = l.base.deadlock := rfl
    have terminal : l.wrapped.base.terminal = l.base.terminal.map (l.base.prog.funcs.length + ·) := rfl
    unfold Program.look
    rw [ran'', same]
    simp only [none_, empty, deadlock, terminal] at e ⊢
    cases fault with
    | true => simp only [ite_true] at e ⊢; cases e; exact ⟨us, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at e ⊢
      cases a : SourceSem.firstIndex (· == .verdict .faults) 0 (l.wrapped.base.slots (pair n v)) with
      | some i => simp only [a] at e ⊢; cases e; exact ⟨us, rfl, rfl⟩
      | none =>
        cases b : SourceSem.firstIndex (· == .verdict .fails) 0 (l.wrapped.base.slots (pair n v)) with
        | some i => simp only [a, b] at e ⊢; cases e; exact ⟨us, rfl, rfl⟩
        | none =>
          simp only [a, b] at e ⊢
          cases t : l.base.terminal with
          | none => simp only [t, Option.map_none] at e ⊢; cases e; exact ⟨us, rfl, rfl⟩
          | some i =>
            simp only [t, Option.map_some, Option.all_some, Bool.and_eq_true] at e term ⊢
            cases c : !(l.base.deadlock && us.isEmpty) with
            | true => simp only [c, ite_true] at e ⊢; cases e; exact ⟨us, rfl, rfl⟩
            | false =>
              simp only [c, Bool.false_eq_true, ite_false] at e ⊢
              have back := fun r (k : eval l.wrapped.base.prog budget []
                  (.call (l.base.prog.funcs.length + i) [.lit (pair n v)]) = r) =>
                asks_drops h term.1 (Nat.le_of_ble_eq_true term.2) k
              cases r : eval l.wrapped.base.prog budget []
                  (.call (l.base.prog.funcs.length + i) [.lit (pair n v)]) with
              | gap g => rw [r] at e; cases e
              | fault => rw [r] at e; rw [back _ r nofun]; cases e; exact ⟨us, rfl, rfl⟩
              | ok u =>
                rw [r] at e; rw [back _ r nofun]
                cases u with
                | bool b => cases b <;> cases e <;> exact ⟨us, rfl, rfl⟩
                | _ => cases e

end F0.V11.Number
