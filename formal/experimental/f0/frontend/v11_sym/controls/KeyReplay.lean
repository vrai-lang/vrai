import SymKeys
import SymInduct

/-!
Replay with deferred map fields. Every write and every ordinary field keeps
its original cell dependencies. A branch may introduce a fresh key only
after checking that those dependencies are closed.
-/

namespace F0.V11.Sym.Keys
open SourceSem (Res)
variable {c : Cube} {ρ σ : Nat → V}

def pairTerms (xs : Entries) : List Sv :=
  xs.map fun (k, v) => .con 0 [k, v]

theorem pairTerms_inst {xs} : insts ρ (pairTerms xs) = pairs ρ xs := by
  simp only [insts_map, pairTerms, pairs, List.map_map]
  rfl

def Map.closed (c : Cube) : Map → Bool
  | .base xs => wfs c (pairTerms xs)
  | .write m k v => m.closed c && k.wf c && v.wf c

theorem Map.same (same : Same c ρ σ) : ∀ {m : Map}, m.closed c = true → m.inst σ = m.inst ρ
  | .base xs, ok => by
    simp only [Map.inst, ← pairTerms_inst]
    exact same_insts same ok
  | .write m k v, ok => by
    simp only [closed, Bool.and_eq_true] at ok
    simp only [Map.inst, same_inst same ok.1.2, same_inst same ok.2, Map.same same ok.1.1]

def Field.closed (c : Cube) : Field → Bool
  | .plain s => s.wf c
  | .indexed m => m.closed c

theorem Record.same {r : Record} (same : Same c ρ σ) (ok : r.args.all (Field.closed c) = true) :
    r.inst σ = r.inst ρ := by
  unfold inst
  congr 1
  refine List.map_congr_left fun f mem => ?_
  have h := List.all_eq_true.mp ok f mem
  cases f with
  | plain s => exact same_inst same h
  | indexed m => exact congrArg V.list (Map.same same (m := m) h)

/-! Range checking. All entries of the old map and the new pair must pass.
No conclusion about ordering, cardinality or duplicate keys follows from this test. -/

private theorem put_all {f : V → Res Bool} {k v : V}
    (new : f (pairOf k v) = .ok true) : ∀ {xs}, allOk f xs = .ok true →
      allOk f (put k v xs) = .ok true
  | [], _ => by simp [put, allOk, new]
  | x :: xs, h => by
    rw [allOk] at h
    split at h <;> try contradiction
    rename_i yes
    have ih := put_all new h
    unfold put
    split
    · contradiction
    · rename_i eq
      cases eq
      split <;> simp [allOk, new, yes, h, ih]
    · rename_i eq
      cases eq
      simp only [allOk, yes, ih]

def accepted : Sx Bool → Bool
  | .ok true => true
  | _ => false

theorem accepted_ok {s} (ok : accepted s = true) : s = .ok true := by
  unfold accepted at ok
  split at ok <;> first | rfl | contradiction

def Map.inRange (defs : Defs) (c : Cube) (n : Nat) (k v : Ty) : Map → Bool
  | .base xs => accepted (sWithin defs c (n + 1) (.map k v) (.list (pairTerms xs)))
  | .write m i s => m.inRange defs c n k v &&
    accepted (sWithin defs c n (.tuple [k, v]) (.con 0 [i, s]))

theorem checkedRange {defs n t s} (sat : c.Sat ρ) (ok : accepted (sWithin defs c n t s) = true) :
    within defs n t (s.inst ρ) = .ok true := by
  have h := within_agrees (defs := defs) (n := n) (t := t) (s := s) sat
  rw [accepted_ok ok] at h
  exact h

theorem Map.inRange_ok {defs n k v} (sat : c.Sat ρ) : ∀ {m : Map}, m.inRange defs c n k v = true →
    allOk (within defs n (.tuple [k, v])) (m.inst ρ) = .ok true
  | .base xs, ok => by
    rw [inRange] at ok
    have h := checkedRange sat ok
    rw [Sv.inst, pairTerms_inst, within] at h
    exact h
  | .write m i s, ok => by
    rw [inRange, Bool.and_eq_true] at ok
    exact put_all (k := i.inst ρ) (v := s.inst ρ) (checkedRange sat ok.2) (inRange_ok sat ok.1)

def Field.inRange (defs : Defs) (c : Cube) (n : Nat) (t : Ty) : Field → Bool
  | .plain s => accepted (sWithin defs c (n + 1) t s)
  | .indexed m => match t with
    | .never => true
    | .map k v => m.inRange defs c n k v
    | _ => false

theorem Field.inRange_ok {defs n t f} (sat : c.Sat ρ) (ok : Field.inRange defs c n t f = true) :
    within defs (n + 1) t (f.inst ρ) = .ok true := by
  cases f with
  | plain s => exact checkedRange (s := s) sat ok
  | indexed m =>
    cases t <;> try contradiction
    · rfl
    · exact Map.inRange_ok sat ok

def ranges (defs : Defs) (c : Cube) (n : Nat) : List Ty → List Field → Bool
  | [], [] => true
  | t :: ts, f :: fs => f.inRange defs c n t && ranges defs c n ts fs
  | _, _ => false

theorem ranges_ok {defs n} (sat : c.Sat ρ) : ∀ {ts fs}, ranges defs c n ts fs = true →
    ts.length = fs.length ∧ allOk (fun (t, v) => within defs (n + 1) t v)
      (ts.zip (fs.map (Field.inst ρ))) = .ok true
  | [], [], _ => ⟨rfl, rfl⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | t :: ts, f :: fs, h => by
    rw [ranges, Bool.and_eq_true] at h
    obtain ⟨len, rest⟩ := ranges_ok sat h.2
    simp only [List.length_cons, len, List.map_cons, List.zip_cons_cons, allOk,
      Field.inRange_ok sat h.1, rest, and_self]

def slots (p : Program) (c : Cube) (r : Record) : Bool :=
  p.invariants.isEmpty && (!p.bounded || match p.state with
    | .data d => match (nth p.prog.defs d).bind (nth · r.tag) with
      | some ts => ranges p.prog.defs c (typeDepth - 2) ts r.args
      | none => false
    | _ => false)

theorem slots_ok {p r} (sat : c.Sat ρ) (ok : slots p c r = true) :
    ∀ q ∈ p.slots (r.inst ρ), q = .verdict .holds := by
  simp only [slots, Bool.and_eq_true, List.isEmpty_iff, Bool.or_eq_true] at ok
  simp only [Program.slots, ok.1, List.map_nil, List.append_nil]
  split
  · rename_i bounded
    have h := ok.2.resolve_left (by simp [bounded])
    split at h <;> try contradiction
    rename_i d state
    split at h <;> try contradiction
    rename_i ts e
    obtain ⟨len, ran⟩ := ranges_ok sat h
    have yes : within p.prog.defs typeDepth p.state (r.inst ρ) = .ok true := by
      rw [state, Record.inst, show typeDepth = (typeDepth - 2 + 1) + 1 from rfl, within, e]
      simp only [List.length_map, len, Nat.beq_refl, ite_true]
      exact ran
    rw [yes]
    intro q m
    rw [List.mem_singleton] at m
    exact m
  · simp

/-! Interpreting fields of a subsequent return. Operands can use the
current key, a literal, or any field of the previous record. Unsupported
syntax fails closed. In particular an indexed field cannot be treated as
an ordinary scalar. -/

def asMap (c : Cube) : Field → Option Map
  | .indexed m => some m
  | .plain s => match base c s with
    | .ok m => some m
    | _ => none

theorem asMap_ok {f m} (sat : c.Sat ρ) (h : asMap c f = some m) :
    f.inst ρ = .list (m.inst ρ) := by
  cases f with
  | indexed => cases h; rfl
  | plain s =>
    cases e : base c s <;> simp [asMap, e] at h
    subst m
    have b := base_agrees (s := s) sat
    rw [e] at b
    exact Res.ok.inj b

def operand (r : Record) (q : Sv) : Core → Option Field
  | .lit v => some (.plain (.val v))
  | .var 0 => some (.plain q)
  | .op (.proj i) [.var 1] => nth r.args i
  | _ => none

variable {p : Prog} {r : Record} {q : Sv}

theorem operand_ok {e f} (n : Nat) (h : operand r q e = some f) :
    eval p (n + 2) [q.inst ρ, r.inst ρ] e = .ok (f.inst ρ) := by
  unfold operand at h
  split at h
  · cases h; rfl
  · cases h; rfl
  · rename_i i
    change opProj i [r.inst ρ] = _
    rw [Record.inst, opProj, Sym.nth_map, h]
    rfl
  · contradiction

def scalar (r : Record) (q : Sv) (e : Core) : Option Sv :=
  match operand r q e with
  | some (.plain s) => some s
  | _ => none

theorem scalar_ok {e s} (n : Nat) (h : scalar r q e = some s) :
    eval p (n + 2) [q.inst ρ, r.inst ρ] e = .ok (s.inst ρ) := by
  unfold scalar at h
  split at h <;> cases h
  rename_i a
  exact operand_ok n a

def operands (r : Record) (q : Sv) : List Core → Option (List Sv)
  | [] => some []
  | e :: es => do return (← scalar r q e) :: (← operands r q es)

theorem operands_ok (n : Nat) : ∀ {es ss}, operands r q es = some ss →
    evals (eval p (n + 2) [q.inst ρ, r.inst ρ]) es = .ok (insts ρ ss)
  | [], _, h => by cases h; rfl
  | e :: es, _, h => by
    rw [operands] at h
    obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs, hs, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [evals, scalar_ok n hv, operands_ok n hs]
    rfl

def buildField (c : Cube) (r : Record) (q : Sv) (e : Core) : Option Field :=
  match e with
  | .op .put [a, k, v] => do
    let m ← asMap c (← operand r q a)
    return .indexed (.write m (← scalar r q k) (← scalar r q v))
  | .op (.proj i) [.var 1] => nth r.args i
  | .op o es => do
    let .ok s := sapply c o (← operands r q es) | none
    return .plain s
  | _ => operand r q e

theorem buildField_ok {e f} (sat : c.Sat ρ) (n : Nat) (h : buildField c r q e = some f) :
    eval p (n + 3) [q.inst ρ, r.inst ρ] e = .ok (f.inst ρ) := by
  unfold buildField at h
  split at h
  · rename_i a k v
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    change (evals (eval p (n + 2) [q.inst ρ, r.inst ρ]) [a, k, v]).bind (apply .put) = _
    simp only [evals, operand_ok (p := p) (ρ := ρ) n hx, asMap_ok sat hm,
      scalar_ok (p := p) (ρ := ρ) n hi, scalar_ok (p := p) (ρ := ρ) n hs]
    rfl
  · rename_i i
    exact operand_ok (e := .op (.proj i) [.var 1]) (n + 1) h
  · rename_i o es _ _
    obtain ⟨ss, hs, h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> cases h
    rename_i he
    change (evals (eval p (n + 2) [q.inst ρ, r.inst ρ]) es).bind (apply o) = _
    rw [operands_ok n hs]
    have yes := apply_agrees (o := o) (ss := ss) sat
    rw [he] at yes
    exact yes
  · exact operand_ok (n + 1) h

def buildFields (c : Cube) (r : Record) (q : Sv) : List Core → Option (List Field)
  | [] => some []
  | e :: es => do return (← buildField c r q e) :: (← buildFields c r q es)

theorem buildFields_ok (sat : c.Sat ρ) (n : Nat) : ∀ {es fs}, buildFields c r q es = some fs →
    evals (eval p (n + 3) [q.inst ρ, r.inst ρ]) es = .ok (fs.map (Field.inst ρ))
  | [], _, h => by cases h; rfl
  | e :: es, _, h => by
    rw [buildFields] at h
    obtain ⟨v, hv, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vs, hs, eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [evals, buildField_ok sat n hv, buildFields_ok sat n hs]
    rfl

/-! A guard can consume a key at most once when every prior write at
that key makes the comparison false. Check the history against the
actual write chain. Merely counting writes would be unsound. -/

def differs : Sx Bool → Bool
  | .ok false => true
  | _ => false

theorem tells_eq {s t} (sat : c.Sat ρ) (h : accepted (c.same sameDepth s t) = true) :
    s.inst ρ = t.inst ρ := by
  have h' := same_tells (n := sameDepth) (a := s) (b := t) sat
  rw [accepted_ok h] at h'
  exact (show true = true ↔ _ from h').mp rfl

theorem tells_ne {s t} (sat : c.Sat ρ) (h : differs (c.same sameDepth s t) = true) :
    s.inst ρ ≠ t.inst ρ := by
  have h' := same_tells (n := sameDepth) (a := s) (b := t) sat
  unfold differs at h
  split at h <;> try contradiction
  rename_i e
  rw [e] at h'
  exact fun eq => Bool.false_ne_true ((show false = true ↔ _ from h').mpr eq)

def Map.ready (c : Cube) (q : Sv) (want : V) : Map → List Sv → Bool
  | .base xs, [] => match common c q xs with
    | some v => accepted (c.same sameDepth v (.val want))
    | none => false
  | .write m k v, i :: is => accepted (c.same sameDepth k i) &&
    differs (c.same sameDepth v (.val want)) && m.ready c q want is
  | _, _ => false

theorem Map.ready_ok {want} (sat : c.Sat ρ) : ∀ {m : Map} {seen},
    m.ready c q want seen = true →
    ∃ x, find (q.inst ρ) (m.inst ρ) = some x ∧ (x = want → q.inst ρ ∉ insts ρ seen)
  | .base xs, [], h => by
    rw [ready] at h
    split at h <;> try contradiction
    rename_i v e
    exact ⟨_, common_sound sat e, by simp [insts]⟩
  | .base _, _ :: _, h | .write .., [], h => by cases h
  | .write m k v, i :: is, h => by
    simp only [ready, Bool.and_eq_true] at h
    obtain ⟨x, e, fresh⟩ := ready_ok sat h.2
    rw [Map.inst, find_put m.valid]
    split
    · exact ⟨_, rfl, fun eq => False.elim (tells_ne sat h.1.2 eq)⟩
    · rename_i ne
      refine ⟨x, e, fun eq => ?_⟩
      rw [insts, List.mem_cons, ← tells_eq sat h.1.1]
      exact fun m => m.elim ne (fresh eq)

structure Rule where
  domain : List V
  index : Nat
  expected : V
  tag : Nat
  fields : List Core

def Rule.test (a : Rule) : Core :=
  .op .eq [.op .get [.op (.proj a.index) [.var 1], .var 0], .lit a.expected]

def Rule.body (a : Rule) : Act := .require a.test (.ret (.con a.tag a.fields))

def Rule.action (a : Rule) : Act := .any (.lit (.list a.domain)) a.body

def parse : Act → Option Rule
  | .any (.lit (.list ids)) (.require (.op .eq
      [.op .get [.op (.proj i) [.var 1], .var 0], .lit v]) (.ret (.con t es))) =>
    some ⟨ids, i, v, t, es⟩
  | _ => none

theorem parse_ok {e a} (h : parse e = some a) : e = a.action := by
  unfold parse at h
  split at h <;> cases h
  rfl

def guardReady (a : Rule) (c : Cube) (r : Record) (q : Sv) (seen : List Sv) : Bool :=
  match (nth r.args a.index).bind (asMap c) with
  | some m => m.ready c q a.expected seen
  | none => false

variable {a : Rule} {seen : List Sv}

theorem guard_ok (sat : c.Sat ρ) (n : Nat) (h : guardReady a c r q seen = true) :
    ∃ b, eval p (n + 5) [q.inst ρ, r.inst ρ] a.test = .ok (.bool b) ∧
      (b = true → q.inst ρ ∉ insts ρ seen) := by
  unfold guardReady at h
  split at h <;> try contradiction
  rename_i m e
  obtain ⟨f, hf, hm⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨x, hx, fresh⟩ := m.ready_ok sat h
  have proj := operand_ok (p := p) (q := q) (r := r) (ρ := ρ)
    (e := .op (.proj a.index) [.var 1]) (n + 1) hf
  rw [asMap_ok sat hm] at proj
  let env := [q.inst ρ, r.inst ρ]
  have get : eval p (n + 4) env (.op .get [.op (.proj a.index) [.var 1], .var 0]) = .ok x := by
    change (evals (eval p (n + 3) env) [.op (.proj a.index) [.var 1], .var 0]).bind (apply .get) = _
    rw [evals, proj]
    change orFault (find (q.inst ρ) (m.inst ρ)) = _
    rw [hx]; rfl
  refine ⟨x.same a.expected, ?_, fun eq => fresh (same_iff.mp eq)⟩
  change (evals (eval p (n + 4) env)
    [.op .get [.op (.proj a.index) [.var 1], .var 0], .lit a.expected]).bind (apply .eq) = _
  rw [evals, get]
  rfl

/-! Replay is over the number of enabled steps, with one child for
all fresh keys. The certificate cannot stop early or discard a branch. -/

inductive Closed (program : Program) : V → Prop where
  | node {v ws} : program.look v = .ok (ws, none) →
      (∀ w ∈ ws, Closed program w) → Closed program v

def replay (program : Program) (a : Rule) : Nat → Cube → Record → List Sv → Bool
  | rounds, c, r, seen =>
    let more := c.add [.fin a.domain]
    let key := Sv.cell c.doms.length
    c.wf && wfs c seen && r.args.all (Field.closed c) && slots program c r &&
      guardReady a more r key seen &&
      match rounds with
      | 0 => decide (a.domain.length = seen.length)
      | n + 1 => match buildFields more r key a.fields with
        | some fs => replay program a n more ⟨a.tag, fs⟩ (key :: seen)
        | none => false

theorem body_ok {program : Program} (sat : c.Sat ρ) (n : Nat)
    (h : guardReady a c r q seen = true)
    (next : q.inst ρ ∉ insts ρ seen → ∃ fs, buildFields c r q a.fields = some fs ∧
      Closed program (Record.inst ρ ⟨a.tag, fs⟩)) :
    Good (run program.prog (n + 6) [q.inst ρ, r.inst ρ] a.body) (Closed program) := by
  obtain ⟨b, e, fresh⟩ := guard_ok (p := program.prog) sat n h
  change Good (onBool (eval program.prog (n + 5) [q.inst ρ, r.inst ρ] a.test)
    (fun _ => Run.after ((evals (eval program.prog (n + 3) [q.inst ρ, r.inst ρ]) a.fields).bind
      fun vs => .ok (.con a.tag vs)) fun v => .done [v] false)
    (fun _ => .done [] false) (.done [] true) .gap) _
  rw [e]
  cases b with
  | false => exact good_none
  | true =>
    obtain ⟨fs, hf, closed⟩ := next (fresh rfl)
    simp only [onBool, buildFields_ok (p := program.prog) sat n hf]
    refine ⟨[Record.inst ρ ⟨a.tag, fs⟩], rfl, ?_⟩
    intro w m
    rw [List.mem_singleton] at m
    rw [m]; exact closed

theorem transition {program : Program} {v : V}
    (code : nth program.prog.acts program.next = some a.action) :
    program.transition v =
      runs (fun k => run program.prog (budget - 2) [k, v] a.body) a.domain := by
  change (match nth program.prog.acts program.next with
    | some b => run program.prog (budget - 1) [v] b
    | none => Run.gap (.frame "action")) = _
  rw [code]
  rfl

theorem replay_ok {program : Program}
    (code : nth program.prog.acts program.next = some a.action)
    (live : program.deadlock = false) :
    ∀ {n} {c : Cube} {r : Record} {seen ρ}, c.Sat ρ → (insts ρ seen).Nodup → insts ρ seen ⊆ a.domain →
      replay program a n c r seen = true → Closed program (r.inst ρ) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro c r seen ρ sat unique domain ok
    rw [replay.eq_def] at ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨⟨wf, refs⟩, deps⟩, valid⟩, ready⟩, rest⟩ := ok
    suffices h : Good (program.transition (r.inst ρ)) (Closed program) by
      obtain ⟨ws, ran, each⟩ := h
      exact .node (look_ok ran (slots_ok sat valid) (.inl live)) each
    rw [transition code]
    apply good_runs
    intro k mem
    let σ := extend ρ c.doms.length [k]
    let key := Sv.cell c.doms.length
    let more := c.add [.fin a.domain]
    have sat' : more.Sat σ := sat_add sat wf (.cons mem .nil)
    have key_eq : key.inst σ = k := extend_at (j := 0) (ws := [k]) rfl
    have same : r.inst σ = r.inst ρ := Record.same same_extend deps
    rw [← key_eq, ← same]
    apply body_ok sat' (budget - 8) ready
    intro fresh
    have past : insts σ seen = insts ρ seen := same_insts same_extend refs
    rw [past, key_eq] at fresh
    have nodup : (insts σ (key :: seen)).Nodup := by
      rw [insts, past, key_eq, List.nodup_cons]
      exact ⟨fresh, unique⟩
    have sub : insts σ (key :: seen) ⊆ a.domain := by
      rw [insts, past, key_eq]
      intro v m
      rcases List.mem_cons.mp m with rfl | u
      · exact mem
      · exact domain u
    cases n with
    | zero =>
      have bound := nodup.length_le_of_subset sub
      rw [insts_length, List.length_cons] at bound
      have : a.domain.length = seen.length := of_decide_eq_true rest
      omega
    | succ n =>
      simp only at rest
      split at rest <;> try contradiction
      rename_i fs e
      exact ⟨fs, e, ih n (Nat.lt_succ_self n) sat' nodup sub rest⟩

def initial (program : Program) (a : Rule) (rounds : Nat) : V → Bool
  | .con t vs => replay program a rounds ⟨[], []⟩ ⟨t, vs.map fun v => .plain (.val v)⟩ []
  | _ => false

theorem initial_ok {program : Program} {v rounds}
    (code : nth program.prog.acts program.next = some a.action) (live : program.deadlock = false)
    (h : initial program a rounds v = true) : Closed program v := by
  unfold initial at h
  split at h <;> try contradiction
  rename_i t vs
  have sat : Cube.Sat ⟨[], []⟩ (fun _ => default) := by
    constructor
    · intro i d e; cases e
    · simp
  have ok := replay_ok code live sat (seen := []) (by simp [insts]) (by simp [insts]) h
  simpa [Record.inst, List.map_map, Function.comp_def, Field.inst, Sv.inst] using ok

/-- A proof contains a length, with neither keys nor states supplied by the writer. -/
structure Certificate where
  rounds : Nat

def rule (program : Program) : Option Rule :=
  (nth program.prog.acts program.next).bind parse

def propose (program : Program) : Option Certificate :=
  (rule program).map fun a => ⟨a.domain.length⟩

def verify (program : Program) (cert : Certificate) : Bool :=
  match rule program with
  | some a => !program.deadlock && !program.starts.isEmpty &&
      program.starts.all (initial program a cert.rounds)
  | none => false

theorem verify_safe {program cert} (ok : verify program cert = true) : program.Safe := by
  unfold verify at ok
  split at ok <;> try contradiction
  rename_i a e
  obtain ⟨body, code, parsed⟩ := Option.bind_eq_some_iff.mp e
  rw [parse_ok parsed] at code
  simp only [Bool.and_eq_true, List.all_eq_true] at ok
  apply inductionSafe (Closed program)
  · exact fun v m => initial_ok code (by simpa using ok.1.1) (ok.2 v m)
  · intro v closed
    cases closed with
    | node look each => exact ⟨_, look, each⟩

/-- Bind the replay to the actual loader. Projected coverage, a failed load
and any unproved obligation leave this experimental route undecided. -/
def checkSource (g : Surface.Graph) (model : String) (cert : Certificate) : Bool :=
  match read g model with
  | .ok program => match program.scope with
    | .full => verify program cert
    | _ => false
  | _ => false

theorem source_safe {g model cert} (h : checkSource g model cert = true) : SafeC g model .full := by
  unfold checkSource at h
  split at h <;> try contradiction
  rename_i program loaded
  split at h <;> try contradiction
  rename_i full
  exact safeC_of_safe ⟨program, ⟨loaded, full⟩, verify_safe h⟩

def automatic (g : Surface.Graph) (model : String) : Bool :=
  match read g model with
  | .ok program => match propose program with
    | some cert => checkSource g model cert
    | none => false
  | _ => false

theorem automatic_safe {g model} (h : automatic g model = true) : SafeC g model .full := by
  unfold automatic at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact source_safe h

end F0.V11.Sym.Keys
