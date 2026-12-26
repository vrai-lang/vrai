import KeyReplay
import V11Step

/-!
Experimental induction for a map of local control states. The invariant
tracks the possible labels at an arbitrary key, never a vector of labels.
Every local arm contributes a transition and a guard to the proof of
progress. A collective arm may replace the entire map.
-/

namespace F0.V11.Sym.Cycles
open SourceSem (Res)

structure Move where
  fn : Nat
  ids : List V
  tag : Nat
  src : V
  dst : V

structure Sync where
  fn : Nat
  ids : List V
  ready : V
  result : Core

def test (v : V) : Core :=
  .op .eq [.op .get [.op (.proj 0) [.var 1], .var 0], .lit v]

def Move.action (m : Move) : Act :=
  .any (.lit (.list m.ids)) (.call m.fn [.var 1, .var 0])

def Move.body (m : Move) : Act :=
  .require (test m.src) (.ret (.con m.tag
    [.op .put [.op (.proj 0) [.var 1], .var 0, .lit m.dst]]))

def Sync.action (z : Sync) : Act := .call z.fn [.var 0]

def Sync.body (z : Sync) : Act :=
  .require (.all (.lit (.list z.ids)) (test z.ready)) (.ret z.result)

def move (p : Prog) : Act → Option Move
  | .any (.lit (.list ids)) (.call f [.var 1, .var 0]) =>
    match nth p.acts f with
    | some (.require (.op .eq [.op .get [.op (.proj 0) [.var 1], .var 0], .lit src])
        (.ret (.con t [.op .put [.op (.proj 0) [.var 1], .var 0, .lit dst]]))) =>
      some ⟨f, ids, t, src, dst⟩
    | _ => none
  | _ => none

def collective (p : Prog) : Act → Option Sync
  | .call f [.var 0] => match nth p.acts f with
    | some (.require (.all (.lit (.list ids))
        (.op .eq [.op .get [.op (.proj 0) [.var 1], .var 0], .lit v])) (.ret e)) =>
      some ⟨f, ids, v, e⟩
    | _ => none
  | _ => none

structure System where
  moves : List Move
  sync : Sync

def parse (p : Prog) : List Act → Option System
  | [] => none
  | [a] => (collective p a).map fun z => ⟨[], z⟩
  | a :: b :: bs => do
    let m ← move p a
    let s ← parse p (b :: bs)
    return ⟨m :: s.moves, s.sync⟩

variable {p : Prog} {s : System}

theorem move_ok {a m} (h : move p a = some m) :
    a = m.action ∧ nth p.acts m.fn = some m.body := by
  unfold move at h
  split at h <;> try contradiction
  split at h <;> cases h
  exact ⟨rfl, by assumption⟩

theorem collective_ok {a z} (h : collective p a = some z) :
    a = z.action ∧ nth p.acts z.fn = some z.body := by
  unfold collective at h
  split at h <;> try contradiction
  split at h <;> cases h
  exact ⟨rfl, by assumption⟩

theorem parse_ok : ∀ {as s}, parse p as = some s →
    as = s.moves.map Move.action ++ [s.sync.action] ∧
    (∀ m ∈ s.moves, nth p.acts m.fn = some m.body) ∧ nth p.acts s.sync.fn = some s.sync.body
  | [], _, h => by cases h
  | [a], _, h => by
    rw [parse, Option.map_eq_some_iff] at h
    obtain ⟨z, hz, rfl⟩ := h
    obtain ⟨rfl, body⟩ := collective_ok hz
    exact ⟨rfl, by simp, body⟩
  | a :: b :: bs, _, h => by
    rw [parse] at h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t, ht, e⟩ := Option.bind_eq_some_iff.mp h
    cases e
    obtain ⟨rfl, body⟩ := move_ok hm
    obtain ⟨eq, each, last⟩ := parse_ok ht
    exact ⟨congrArg (m.action :: ·) eq, by simp [body]; exact each, last⟩

def System.labels (s : System) : List V := s.sync.ready :: s.moves.map Move.src

def state (tag : Nat) (xs : List V) : V := .con tag [.list xs]

structure Schema where
  tag : Nat
  key : Ty
  value : Ty

def infer (b : Program) (tag : Nat) : Option Schema := do
  let .data d := b.state | none
  let [.map k v] ← (nth b.prog.defs d).bind (nth · tag) | none
  return ⟨tag, k, v⟩

def range (p : Prog) (a : Schema) := within p.defs (typeDepth - 2) (.tuple [a.key, a.value])

structure Valid (p : Prog) (a : Schema) (s : System) (xs : List V) : Prop where
  pairs : ∀ x ∈ xs, ∃ k v, x = pairOf k v
  typed : allOk (range p a) xs = .ok true
  total : ∀ k ∈ s.sync.ids, ∃ v, find k xs = some v ∧ v ∈ s.labels

variable {a : Schema} {xs : List V}

def yes : Res Bool → Bool
  | .ok true => true
  | _ => false

theorem yes_ok {x} (h : yes x = true) : x = .ok true := by
  unfold yes at h
  split at h <;> first | rfl | contradiction

def pair : V → Bool
  | .con 0 [_, _] => true
  | _ => false

def valid (p : Prog) (a : Schema) (s : System) : V → Bool
  | .con t [.list xs] => t == a.tag && xs.all pair && yes (allOk (range p a) xs) &&
    s.sync.ids.all fun k => match find k xs with
      | some v => mem v s.labels
      | none => false
  | _ => false

theorem valid_ok {v} (h : valid p a s v = true) :
    ∃ xs, v = state a.tag xs ∧ Valid p a s xs := by
  unfold valid at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨rfl, pairs⟩, typed⟩, total⟩ := h
  refine ⟨_, rfl, ?_, yes_ok typed, ?_⟩
  · intro x hx
    have e := pairs x hx
    unfold pair at e
    split at e <;> try contradiction
    exact ⟨_, _, rfl⟩
  · intro k hk
    specialize total k hk
    split at total <;> try contradiction
    exact ⟨_, by assumption, mem_iff.mp total⟩

theorem valid_slots {b : Program} {tag} (schema : infer b tag = some a)
    (noInv : b.invariants = []) (v : Valid b.prog a s xs) :
    ∀ q ∈ b.slots (state a.tag xs), q = .verdict .holds := by
  unfold infer at schema
  cases st : b.state <;> simp only [st] at schema <;> try contradiction
  rename_i d
  obtain ⟨ts, types, h⟩ := Option.bind_eq_some_iff.mp schema
  split at h <;> cases h
  rename_i key value
  have ok : within b.prog.defs typeDepth b.state (state tag xs) = .ok true := by
    rw [st, state, show typeDepth = (typeDepth - 2 + 1) + 1 from rfl, within, types]
    change (match allOk (range b.prog ⟨tag,key,value⟩) xs with
      | .ok true => Res.ok true
      | r => r) = _
    rw [v.typed]
  simp only [Program.slots, noInv, List.map_nil, List.append_nil, ok]
  split <;> simp <;> rfl

def compatible (p : Prog) (a : Schema) (s : System) (m : Move) : Bool :=
  (V.list m.ids).same (.list s.sync.ids) && m.tag == a.tag && mem m.dst s.labels &&
    s.sync.ids.all (fun i => yes (range p a (pairOf i m.dst)))

structure Fits (p : Prog) (a : Schema) (s : System) (m : Move) : Prop where
  ids : m.ids = s.sync.ids
  tag : m.tag = a.tag
  dst : m.dst ∈ s.labels
  typed : ∀ k ∈ s.sync.ids, range p a (pairOf k m.dst) = .ok true

theorem compatible_ok {m} (h : compatible p a s m = true) : Fits p a s m := by
  simp only [compatible, Bool.and_eq_true, same_iff, V.list.injEq, beq_iff_eq, mem_iff,
    List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun k hk => yes_ok (h.2 k hk)⟩

theorem Valid.put {m k} (v : Valid p a s xs) (ok : Fits p a s m) (hk : k ∈ s.sync.ids) :
    Valid p a s (F0.V11.put k m.dst xs) := by
  refine ⟨put_pairs v.pairs, Keys.put_all (ok.typed k hk) v.typed, ?_⟩
  intro i hi
  rw [find_put v.pairs]
  split
  · exact ⟨_, rfl, ok.dst⟩
  · exact v.total i hi

/-! The two abstractions of a step are deliberately separate. A local
step can stutter at a key or take a declared transition. In a collective
step *every* key must have been ready, and may take any valid label. -/

abbrev Change := V × V

def stationary (s : System) : List Change := s.labels.map fun v => (v, v)
def changes (s : System) : List Change :=
  stationary s ++ s.moves.map fun m => (m.src, m.dst)
def resets (s : System) : List Change := s.labels.map fun v => (s.sync.ready, v)

def Observed (xs ys : List V) (k : V) (c : Change) : Prop :=
  find k xs = some c.1 ∧ find k ys = some c.2

def Related (s : System) (xs ys : List V) (cs : List Change) : Prop :=
  ∀ k ∈ s.sync.ids, ∃ c ∈ cs, Observed xs ys k c

def Successor (p : Prog) (a : Schema) (s : System) (xs : List V) (w : V) : Prop :=
  ∃ ys, w = state a.tag ys ∧ Valid p a s ys ∧
    (Related s xs ys (changes s) ∨ Related s xs ys (resets s))

theorem write_ok {m k} (v : Valid p a s xs) (ok : Fits p a s m) (hm : m ∈ s.moves)
    (hk : k ∈ s.sync.ids) (e : find k xs = some m.src) :
    Successor p a s xs (state a.tag (put k m.dst xs)) := by
  refine ⟨_, rfl, v.put ok hk, .inl ?_⟩
  intro i hi
  by_cases eq : i = k
  · subst i
    exact ⟨(m.src, m.dst), List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩),
      e, by rw [find_put v.pairs, ite_eq_left rfl]⟩
  · obtain ⟨u, hu, inside⟩ := v.total i hi
    exact ⟨(u, u), List.mem_append_left _ (List.mem_map.mpr ⟨_, inside, rfl⟩),
      hu, by rw [find_put v.pairs, ite_eq_right eq]; exact hu⟩

theorem universal {f : V → Res V} {P : V → Prop} : ∀ {ids : List V},
    (∀ i ∈ ids, ∃ b, f i = .ok (.bool b) ∧ (b = true ↔ P i)) →
    ∃ b, quant true f ids = .ok (.bool b) ∧ (b = true ↔ ∀ i ∈ ids, P i)
  | [], _ => ⟨true, rfl, by simp⟩
  | i :: ids, h => by
    obtain ⟨b, e, eq⟩ := h i List.mem_cons_self
    obtain ⟨t, et, rest⟩ := universal (ids := ids) fun j hj => h j (List.mem_cons_of_mem _ hj)
    cases b
    · exact ⟨false, by rw [quant, e], by simp [← eq]⟩
    · exact ⟨t, by rw [quant, e]; exact et, by simp [← eq, rest]⟩

theorem all_true {f : V → Res V} : ∀ {ids}, (∀ i ∈ ids, f i = .ok (.bool true)) →
    quant true f ids = .ok (.bool true)
  | [], _ => rfl
  | i :: ids, h => by
    rw [quant, h i List.mem_cons_self]
    exact all_true (ids := ids) fun j hj => h j (List.mem_cons_of_mem _ hj)

/-- The extra conclusion about an empty result composes through both
kinds of nondeterminism, so enabledness never relies on a chosen ID. -/
def Checked (r : Run) (Q : V → Prop) (empty : Prop) : Prop :=
  ∃ ws, r = .done ws false ∧ (∀ w ∈ ws, Q w) ∧ (ws = [] → empty)

theorem Checked.join {r t Q A B} (h : Checked r Q A) (k : Checked t Q B) :
    Checked (r.join t) Q (A ∧ B) := by
  obtain ⟨xs, rfl, hx, ex⟩ := h
  obtain ⟨ys, rfl, hy, ey⟩ := k
  refine ⟨xs ++ ys, rfl, fun w hw => (List.mem_append.mp hw).elim (hx w) (hy w), fun e => ?_⟩
  obtain ⟨a, b⟩ := List.append_eq_nil_iff.mp e
  exact ⟨ex a, ey b⟩

theorem Checked.weaken {r Q A B} (h : Checked r Q A) (f : A → B) : Checked r Q B :=
  let ⟨ws, e, q, no⟩ := h
  ⟨ws, e, q, fun eq => f (no eq)⟩

theorem check_runs {α} {f : α → Run} {Q} {P : α → Prop} : ∀ {as},
    (∀ i ∈ as, Checked (f i) Q (P i)) → Checked (runs f as) Q (∀ i ∈ as, P i)
  | [], _ => ⟨[], rfl, by simp, by simp⟩
  | i :: is, h => by
    have tail := check_runs (as := is) fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ((h i List.mem_cons_self).join tail).weaken (by simp)

theorem eval_test {k u} (tag n : Nat) (want : V) (e : find k xs = some u) :
    eval p (n + 4) [k, state tag xs] (test want) = .ok (.bool (u.same want)) := by
  have get : eval p (n + 3) [k, state tag xs] (.op .get [.op (.proj 0) [.var 1], .var 0]) =
      .ok u := by
    change orFault (find k xs) = _
    rw [e]; rfl
  change (evals (eval p (n + 3) [k, state tag xs])
    [.op .get [.op (.proj 0) [.var 1], .var 0], .lit want]).bind (apply .eq) = _
  rw [evals, get]
  rfl

def Disabled (xs : List V) (m : Move) : Prop := ∀ k ∈ m.ids, find k xs ≠ some m.src

theorem local_ok {m} (v : Valid p a s xs) (hm : m ∈ s.moves) (ok : Fits p a s m)
    (code : nth p.acts m.fn = some m.body) :
    Checked (run p (budget - 2) [state a.tag xs] m.action)
      (Successor p a s xs) (Disabled xs m) := by
  let st := state a.tag xs
  change Checked (runs (fun k => run p (budget - 3) [k, st] (.call m.fn [.var 1, .var 0]))
    m.ids) _ _
  apply check_runs (P := fun k => find k xs ≠ some m.src)
  intro k hk
  rw [ok.ids] at hk
  obtain ⟨u, hu, _⟩ := v.total k hk
  change Checked (match nth p.acts m.fn with
    | some b => run p (budget - 4) [k, st] b
    | none => Run.gap (.frame "action")) _ _
  rw [code]
  change Checked (onBool (eval p (budget - 5) [k, st] (test m.src))
    (fun _ => Run.done [state m.tag (put k m.dst xs)] false) (fun _ => .done [] false)
    (.done [] true) .gap) _ _
  have guard : eval p (budget - 5) [k, st] (test m.src) = .ok (.bool (u.same m.src)) :=
    eval_test a.tag (budget - 9) m.src hu
  rw [guard]
  cases e : u.same m.src with
  | false =>
    refine ⟨[], rfl, by simp, fun _ f => ?_⟩
    exact Bool.false_ne_true (e.symm.trans (same_iff.mpr (Option.some.inj (hu.symm.trans f))))
  | true =>
    rw [ok.tag]
    refine ⟨[state a.tag (put k m.dst xs)], rfl, ?_, by simp⟩
    intro w hw
    rw [List.mem_singleton.mp hw]
    exact write_ok v ok hm hk (hu.trans (congrArg some (same_iff.mp e)))

def Ready (s : System) (xs : List V) : Prop :=
  ∀ k ∈ s.sync.ids, find k xs = some s.sync.ready

theorem covered (v : Valid p a s xs) (fit : ∀ m ∈ s.moves, Fits p a s m)
    (noneEnabled : ∀ m ∈ s.moves, Disabled xs m) : Ready s xs := by
  intro i hi
  obtain ⟨u, hu, inside⟩ := v.total i hi
  rcases List.mem_cons.mp inside with rfl | h
  · exact hu
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
  exact False.elim (noneEnabled m hm i (by rw [(fit m hm).ids]; exact hi) hu)

def free : Cube := ⟨[.any], []⟩

def reset (p : Prog) (s : System) : Option V :=
  match sev p free (budget - 5) [.cell 0] s.sync.result with
  | .ok r => r.known free
  | _ => none

theorem reset_ok {w} (st : V) (h : reset p s = some w) :
    eval p (budget - 5) [st] s.sync.result = .ok w := by
  have sat : free.Sat (fun _ => st) := by
    constructor
    · intro i d hd
      cases i <;> cases hd
      trivial
    · simp [free]
  unfold reset at h
  split at h <;> try contradiction
  rename_i r e
  have yes := sev_ok sat e
  rw [known_sound sat h] at yes
  exact yes

theorem sync_ok {w} (v : Valid p a s xs) (code : nth p.acts s.sync.fn = some s.sync.body)
    (ret : reset p s = some w) (validW : valid p a s w = true) :
    Checked (run p (budget - 2) [state a.tag xs] s.sync.action)
      (Successor p a s xs) (¬Ready s xs) := by
  let st := state a.tag xs
  let f := fun k => eval p (budget - 5) [k, st] (test s.sync.ready)
  have each : ∀ k ∈ s.sync.ids, ∃ b, f k = .ok (.bool b) ∧
      (b = true ↔ find k xs = some s.sync.ready) := by
    intro k hk
    obtain ⟨u, hu, _⟩ := v.total k hk
    exact ⟨_, eval_test a.tag (budget - 9) _ hu, by rw [hu, same_iff, Option.some.injEq]⟩
  obtain ⟨b, guard, eq⟩ := universal each
  change Checked (match nth p.acts s.sync.fn with
    | some act => run p (budget - 3) [st] act
    | none => Run.gap (.frame "action")) _ _
  rw [code]
  change Checked (onBool (quant true f s.sync.ids)
    (fun _ => Run.after (eval p (budget - 5) [st] s.sync.result) fun r => .done [r] false)
    (fun _ => .done [] false) (.done [] true) .gap) _ _
  rw [guard, reset_ok st ret]
  cases b
  · exact ⟨[], rfl, by simp, fun _ h => Bool.false_ne_true (eq.mpr h)⟩
  · refine ⟨[w], rfl, ?_, by simp⟩
    intro y hy
    rw [List.mem_singleton.mp hy]
    obtain ⟨ys, hw, vy⟩ := valid_ok validW
    refine ⟨_, hw, vy, .inr ?_⟩
    intro k hk
    obtain ⟨u, hu, mem⟩ := vy.total k hk
    exact ⟨(_, u), List.mem_map.mpr ⟨_, mem, rfl⟩, eq.mp rfl k hk, hu⟩

theorem arms_ok {w} (v : Valid p a s xs) (fit : ∀ m ∈ s.moves, Fits p a s m)
    (code : ∀ m ∈ s.moves, nth p.acts m.fn = some m.body)
    (last : nth p.acts s.sync.fn = some s.sync.body) (ret : reset p s = some w)
    (validW : valid p a s w = true) :
    ∀ ms : List Move, (∀ m ∈ ms, m ∈ s.moves) →
    Checked (runs (run p (budget - 2) [state a.tag xs]) (ms.map Move.action ++ [s.sync.action]))
      (Successor p a s xs) ((∀ m ∈ ms, Disabled xs m) ∧ ¬Ready s xs)
  | [], _ => by
    have endRun : Checked (.done [] false) (Successor p a s xs) True := ⟨[], rfl, by simp, by simp⟩
    exact ((sync_ok v last ret validW).join endRun).weaken fun h => ⟨by simp, h.1⟩
  | m :: ms, sub => by
    have hm := sub m List.mem_cons_self
    have tail := arms_ok v fit code last ret validW ms fun i hi => sub i (List.mem_cons_of_mem _ hi)
    exact ((local_ok v hm (fit m hm) (code m hm)).join tail).weaken
      fun h => ⟨List.forall_mem_cons.mpr ⟨h.1, h.2.1⟩, h.2.2⟩

/-! Evaluate a two-key, two-state predicate over abstract transitions.
Independent observations overapproximate both distinct and aliased keys.
Any unsupported expression on a live path leaves the check undecided. -/

def probeStep (x y : Change) (recur : Core → Option Bool) : Core → Option Bool
    | .lit (.bool b) => some b
    | .ite c t f => do
      if ← recur c then recur t else recur f
    | .op .eq [.op .get [.op (.proj 0) [.var 3], .var 1], .lit v] => some (x.1.same v)
    | .op .eq [.op .get [.op (.proj 0) [.var 2], .var 1], .lit v] => some (x.2.same v)
    | .op .eq [.op .get [.op (.proj 0) [.var 3], .var 0], .lit v] => some (y.1.same v)
    | .op .eq [.op .get [.op (.proj 0) [.var 2], .var 0], .lit v] => some (y.2.same v)
    | _ => none

def probe (x y : Change) : Nat → Core → Option Bool
  | 0 => fun _ => none
  | n + 1 => probeStep x y (probe x y n)

theorem probe_ok {ys i j x y} (tag : Nat) (hi : Observed xs ys i x) (hj : Observed xs ys j y) :
    ∀ {n e b}, probe x y n e = some b →
    eval p (n + 3) [j, i, state tag ys, state tag xs] e = .ok (.bool b)
  | 0, _, _, h => by cases h
  | n + 1, e, b, h => by
    let env := [j, i, state tag ys, state tag xs]
    rw [probe] at h
    unfold probeStep at h
    split at h
    · cases h; rfl
    · rename_i c t f
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
      change onBool (eval p (n + 3) env c) (fun _ => eval p (n + 3) env t)
        (fun _ => eval p (n + 3) env f) .fault .gap = _
      rw [probe_ok tag hi hj hd]
      cases d
      · exact probe_ok tag hi hj (e := f) (n := n) h
      · exact probe_ok tag hi hj (e := t) (n := n) h
    · rename_i v
      cases h
      change (evals (eval p (n + 3) env)
        [.op .get [.op (.proj 0) [.var 3], .var 1], .lit v]).bind (apply .eq) = _
      rw [evals, show eval p (n + 3) env (.op .get [.op (.proj 0) [.var 3], .var 1]) = .ok x.1
        from show orFault (find i xs) = _ by rw [hi.1]; rfl]
      rfl
    · rename_i v
      cases h
      change (evals (eval p (n + 3) env)
        [.op .get [.op (.proj 0) [.var 2], .var 1], .lit v]).bind (apply .eq) = _
      rw [evals, show eval p (n + 3) env (.op .get [.op (.proj 0) [.var 2], .var 1]) = .ok x.2
        from show orFault (find i ys) = _ by rw [hi.2]; rfl]
      rfl
    · rename_i v
      cases h
      change (evals (eval p (n + 3) env)
        [.op .get [.op (.proj 0) [.var 3], .var 0], .lit v]).bind (apply .eq) = _
      rw [evals, show eval p (n + 3) env (.op .get [.op (.proj 0) [.var 3], .var 0]) = .ok y.1
        from show orFault (find j xs) = _ by rw [hj.1]; rfl]
      rfl
    · rename_i v
      cases h
      change (evals (eval p (n + 3) env)
        [.op .get [.op (.proj 0) [.var 2], .var 0], .lit v]).bind (apply .eq) = _
      rw [evals, show eval p (n + 3) env (.op .get [.op (.proj 0) [.var 2], .var 0]) = .ok y.2
        from show orFault (find j ys) = _ by rw [hj.2]; rfl]
      rfl
    · contradiction

def covers (cs : List Change) (body : Core) : Bool :=
  cs.all fun x => cs.all fun y => probe x y (budget - 6) body == some true

def property (p : Prog) (s : System) (k : StepProperty) : Bool :=
  match nth p.funcs k.pred with
  | some (.all (.lit (.list is)) (.all (.lit (.list js)) body)) =>
    (V.list is).same (.list s.sync.ids) && (V.list js).same (.list s.sync.ids) &&
      covers (changes s) body && covers (resets s) body
  | _ => false

theorem property_ok {ys} {b : Program} {k} (tag : Nat)
    (rel : Related s xs ys (changes s) ∨ Related s xs ys (resets s))
    (ok : property b.prog s k = true) :
    b.holds k.pred [state tag xs, state tag ys] = .ok true := by
  unfold property at ok
  split at ok <;> try contradiction
  rename_i is js body code
  simp only [Bool.and_eq_true, same_iff, V.list.injEq] at ok
  rw [ok.1.1.1, ok.1.1.2] at code
  have both : ∃ cs, Related s xs ys cs ∧ covers cs body = true :=
    rel.elim (fun h => ⟨_, h, ok.1.2⟩) (fun h => ⟨_, h, ok.2⟩)
  obtain ⟨cs, h, checked⟩ := both
  simp only [covers, List.all_eq_true, beq_iff_eq] at checked
  have ran : eval b.prog budget [] (.call k.pred [.lit (state tag xs), .lit (state tag ys)]) =
      .ok (.bool true) := by
    change (match nth b.prog.funcs k.pred with
      | some e => eval b.prog (budget - 1) [state tag ys, state tag xs] e
      | none => bad "function") = _
    rw [code]
    change quant true (fun i => quant true (fun j => eval b.prog (budget - 3)
      [j, i, state tag ys, state tag xs] body) s.sync.ids) s.sync.ids = _
    apply all_true
    intro i hi
    apply all_true
    intro j hj
    obtain ⟨x, hx, ex⟩ := h i hi
    obtain ⟨y, hy, ey⟩ := h j hj
    exact probe_ok tag ex ey (checked x hx y hy)
  unfold Program.holds
  simp only [List.map_cons, List.map_nil, ran]

theorem scan_ok {ys} {b : Program} (tag : Nat)
    (rel : Related s xs ys (changes s) ∨ Related s xs ys (resets s)) :
    ∀ {ks}, ks.all (property b.prog s) = true →
    b.scan ⟨state tag xs, state tag ys⟩ ks = .ok none
  | [], _ => rfl
  | k :: ks, ok => by
    rw [List.all_cons, Bool.and_eq_true] at ok
    rw [Program.scan, scan_ok tag rel ok.2]
    simp only [property_ok tag rel ok.1]

/-! Close the invariant on *every* successor before judging the edge.
No projection of a step obligation to plain state safety is used. -/

def check (c : StepContext) (s : System) (tag : Nat) : Bool :=
  let b := c.context.base
  match infer b tag, reset b.prog s with
  | some a, some w =>
    c.context.constraints.isEmpty && b.invariants.isEmpty && !b.starts.isEmpty &&
    b.starts.all (valid b.prog a s) && valid b.prog a s w &&
    s.moves.all (compatible b.prog a s) && c.properties.all (property c.table.prog s)
  | _, _ => false

def verify (c : StepContext) : Bool :=
  let b := c.context.base
  match nth b.prog.acts b.next with
  | some (.arms as) => match parse b.prog as with
    | some s => match s.moves.head? with
      | some m => check c s m.tag
      | none => false
    | none => false
  | _ => false

theorem verify_safe {c : StepContext} (h : verify c = true) : c.Safe := by
  simp only [verify] at h
  split at h <;> try contradiction
  rename_i as code
  split at h <;> try contradiction
  rename_i s parsed
  split at h <;> try contradiction
  rename_i first _
  simp only [check] at h
  split at h <;> try contradiction
  rename_i a w schema ret
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨freeC, noInv⟩, _⟩, starts⟩, validW⟩, compatibleMoves⟩, props⟩ := h
  obtain ⟨rfl, each, last⟩ := parse_ok parsed
  let b := c.context.base
  have fits : ∀ m ∈ s.moves, Fits b.prog a s m := fun m hm => compatible_ok (compatibleMoves m hm)
  let I := fun v => ∃ xs, v = state a.tag xs ∧ Valid b.prog a s xs
  have initial : ∀ v ∈ b.starts, I v := fun v m => valid_ok (starts v m)
  have step : ∀ v, I v → ∃ ws, b.look v = .ok (ws, none) ∧
      ∀ u ∈ ws, I u ∧ c.table.scan ⟨v, u⟩ c.properties = .ok none := by
    rintro _ ⟨xs, rfl, v⟩
    have ran : b.transition (state a.tag xs) =
        runs (run b.prog (budget - 2) [state a.tag xs])
          (s.moves.map Move.action ++ [s.sync.action]) := by
      change (match nth c.context.base.prog.acts c.context.base.next with
        | some act => run b.prog (budget - 1) [state a.tag xs] act
        | none => Run.gap (.frame "action")) = _
      rw [code]; rfl
    obtain ⟨ws, done, post, live⟩ := arms_ok v fits each last ret validW s.moves fun _ e => e
    have nonempty : ws ≠ [] := fun e => (live e).2 (covered v fits (live e).1)
    refine ⟨_, look_ok (ran.trans done) (valid_slots schema noInv v) (.inr (.inl nonempty)), ?_⟩
    intro u mem
    obtain ⟨ys, rfl, vy, rel⟩ := post u mem
    exact ⟨⟨_, rfl, vy⟩, scan_ok a.tag rel (List.all_eq_true.mpr props)⟩
  constructor
  · have safe : b.Safe := by
      apply inductionSafe I initial
      intro v hv
      obtain ⟨ws, look, post⟩ := step v hv
      exact ⟨_, look, fun u m => (post u m).1⟩
    unfold Context.Safe
    rw [freeC]
    exact safe
  · have inside : ∀ v, c.context.Within v → I v := by
      intro v hv
      induction hv with
      | start m _ => exact initial _ m
      | @step v u _ m _ ih =>
        obtain ⟨ws, look, post⟩ := step v ih
        change u ∈ b.edges v at m
        simp only [Program.edges, look, mem_dedup] at m
        exact (post u m).1
    intro e taken
    obtain ⟨ws, look, post⟩ := step _ (inside _ taken.inside)
    have m : e.target ∈ b.edges e.source := taken.raw
    simp only [Program.edges, look, mem_dedup] at m
    unfold StepContext.judge
    split
    · rfl
    · exact (post e.target m).2

def automatic (g : Surface.Graph) (model : String) (scope : F0.Canonical.Coverage) : Bool :=
  match readS g model with
  | .ok c => decide (c.context.base.scope = scope) && verify c
  | _ => false

theorem automatic_safe {g model scope} (h : automatic g model scope = true) : SafeS g model scope := by
  unfold automatic at h
  split at h <;> try contradiction
  rename_i c e
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨c, ⟨e, h.1⟩, verify_safe h.2⟩

end F0.V11.Sym.Cycles
