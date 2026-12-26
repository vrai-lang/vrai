import SymSound
import V11OrbitOps

/-!
Experimental checked map expressions. A map can keep a symbolic write even when no
single Sv can represent its result. A pending read is not evidence of success.
Only project returns an ordinary evaluator answer.
-/

namespace F0.V11.Sym.Keys
open SourceSem (Res)

variable {c : Cube} {ρ : Nat → V}

abbrev Entries := List (Sv × Sv)

def pairs (ρ : Nat → V) (xs : Entries) : List V :=
  xs.map fun (k, v) => pairOf (k.inst ρ) (v.inst ρ)

/-- Check the premise of find_put, including entries beyond the first match. -/
def entries (c : Cube) : List Sv → Option Entries
  | [] => some []
  | s :: ss => match s.fields c with
    | some (0, [k, v]) => ((k, v) :: ·) <$> entries c ss
    | _ => none

theorem entries_sound (sat : c.Sat ρ) : ∀ {ss xs}, entries c ss = some xs →
    insts ρ ss = pairs ρ xs
  | [], _, h => by cases h; rfl
  | s :: ss, _, h => by
    unfold entries at h
    split at h <;> try contradiction
    rename_i k v e
    cases hs : entries c ss with
    | none => simp [hs] at h
    | some xs =>
      rw [hs] at h
      cases h
      rw [insts, fields_sound sat e, entries_sound sat hs]
      rfl

inductive Map where
  | base (xs : Entries)
  | write (m : Map) (key value : Sv)

def Map.inst (ρ : Nat → V) : Map → List V
  | .base xs => pairs ρ xs
  | .write m k v => put (k.inst ρ) (v.inst ρ) (m.inst ρ)

def Map.value (ρ : Nat → V) (m : Map) : V := .list (m.inst ρ)

theorem Map.valid (m : Map) : ∀ p ∈ m.inst ρ, ∃ k v, p = pairOf k v := by
  induction m with
  | base xs =>
    intro p hp
    obtain ⟨⟨k, v⟩, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨_, _, rfl⟩
  | write m k v ih => exact put_pairs ih

def base (c : Cube) (s : Sv) : Sx Map :=
  match s.elems c >>= entries c with
  | some xs => .ok (.base xs)
  | none => .need .stuck

theorem base_agrees {s : Sv} (sat : c.Sat ρ) :
    Agrees (Map.value ρ) (.ok (s.inst ρ)) (base c s) := by
  unfold base
  split
  · rename_i xs h
    obtain ⟨ss, a, b⟩ := Option.bind_eq_some_iff.mp h
    rw [elems_sound sat a, entries_sound sat b]
    rfl
  · trivial

/-- Follow the map argument through writes. Each operand gets exactly its
canonical fuel. Even a shadowed write must evaluate its key and payload. -/
def evalMap (p : Prog) (c : Cube) (env : List Sv) : Nat → Core → Sx Map
  | 0, _ => .need .stuck
  | n + 1, e => match e with
    | .op .put [m, k, v] => (evalMap p c env n m).bind fun a =>
      (sev p c n env k).bind fun key =>
      (sev p c n env v).bind fun value => .ok (.write a key value)
    | _ => (sev p c (n + 1) env e).bind (base c)

private theorem evals_bind {α} {f : Core → Res V} {e es} {k : List V → Res α} :
    (evals f (e :: es)).bind k =
      (f e).bind fun v => (evals f es).bind fun vs => k (v :: vs) := by
  rw [evals_cons]
  cases f e <;> cases evals f es <;> rfl

theorem evalMap_agrees {p} {env : List Sv} (sat : c.Sat ρ) : ∀ {n e},
    Agrees (Map.value ρ) (eval p n (env.map (Sv.inst ρ)) e) (evalMap p c env n e)
  | 0, _ => trivial
  | n + 1, e => by
    unfold evalMap
    split
    · rename_i m k v
      let ev := eval p n (env.map (Sv.inst ρ))
      change Agrees _ ((evals ev [m, k, v]).bind (apply .put)) _
      simp only [evals_bind]
      exact (evalMap_agrees (p := p) (env := env) (n := n) (e := m) sat).bind fun _ =>
        (sev_agrees (p := p) (env := env) (n := n) (e := k) sat).bind fun _ =>
        (sev_agrees (p := p) (env := env) (n := n) (e := v) sat).bind fun _ => rfl
    · have h := sev_agrees (p := p) (n := n + 1) (env := env) (e := e) sat
      cases he : sev p c (n + 1) env e with
      | ok s => rw [he] at h; rw [show eval _ _ _ _ = _ from h]; exact base_agrees sat
      | need => trivial
      | fault => rwa [he] at h

/-- A deferred selector. The query can be independent of every write key. -/
structure Read where
  map : Map
  key : Sv

def Read.inst (ρ : Nat → V) (r : Read) : Option V :=
  find (r.key.inst ρ) (r.map.inst ρ)

theorem read_write {m : Map} {k v q : Sv} :
    Read.inst ρ ⟨.write m k v, q⟩ =
      if q.inst ρ = k.inst ρ then some (v.inst ρ) else Read.inst ρ ⟨m, q⟩ :=
  find_put m.valid

/-- Updating to a value preserves that value wherever it already held,
including when the queried key may alias the write key. -/
theorem preserve {m : Map} {k v q : Sv} (h : Read.inst ρ ⟨m, q⟩ = some (v.inst ρ)) :
    Read.inst ρ ⟨.write m k v, q⟩ = some (v.inst ρ) := by
  rw [read_write, h]
  split <;> rfl

/-- Write priority is newest first. The base keeps the first-match order
of find, even if keys repeat or the input is not sorted. -/
def Map.order : Map → Entries
  | .base xs => xs
  | .write m k v => (k, v) :: m.order

theorem order_sound {q : V} (m : Map) :
    find q (pairs ρ m.order) = find q (m.inst ρ) := by
  induction m with
  | base => rfl
  | write m k v ih =>
    change find q (pairOf _ _ :: pairs ρ m.order) = find q (put _ _ (m.inst ρ))
    rw [find_cons, find_put m.valid, ih]

def lookup (c : Cube) (q : Sv) : Entries → Sr
  | [] => .fault
  | (k, v) :: xs => (c.same sameDepth q k).bind fun
    | true => .ok v
    | false => lookup c q xs

theorem lookup_agrees {q : Sv} (sat : c.Sat ρ) : ∀ {xs},
    Agrees (Sv.inst ρ) (orFault (find (q.inst ρ) (pairs ρ xs))) (lookup c q xs)
  | [] => rfl
  | (k, v) :: xs => by
    change Agrees _ (orFault (find _ (pairOf _ _ :: pairs ρ xs))) _
    rw [find_cons, lookup]
    have h := same_tells (a := q) (b := k) (n := sameDepth) sat
    cases he : c.same sameDepth q k with
    | need => trivial
    | fault => rw [he] at h; cases h
    | ok b =>
      rw [he] at h
      change b = true ↔ _ at h
      cases b
      · rw [ite_eq_right (fun e => Bool.false_ne_true (h.mpr e))]; exact lookup_agrees sat
      · rw [ite_eq_left (h.mp rfl)]; rfl

/-- Check a contiguous run of existing slots. This visits the map, never
branches on the possible values of the process id. -/
def uniform (c : Cube) (v : Sv) : Int → Entries → Bool
  | _, [] => true
  | lo, (k, w) :: xs =>
    match c.same sameDepth k (.val (.int lo)), c.same sameDepth w v with
    | .ok true, .ok true => uniform c v (lo + 1) xs
    | _, _ => false

private theorem equal {s t : Sv} (sat : c.Sat ρ) (h : c.same sameDepth s t = .ok true) :
    s.inst ρ = t.inst ρ := by
  have e := same_tells (a := s) (b := t) (n := sameDepth) sat
  rw [h] at e
  exact (show true = true ↔ _ from e).mp rfl

theorem uniform_sound {v : Sv} {i : Int} (sat : c.Sat ρ) : ∀ {lo xs},
    uniform c v lo xs = true → lo ≤ i → i < lo + xs.length →
    find (.int i) (pairs ρ xs) = some (v.inst ρ)
  | _, [], _, l, h => by simp at h; omega
  | lo, (k, w) :: xs, ok, l, h => by
    rw [uniform] at ok
    split at ok <;> try contradiction
    rename_i hk hw
    change find _ (pairOf (k.inst ρ) (w.inst ρ) :: pairs ρ xs) = _
    rw [find_cons, equal sat hk, equal sat hw, Sv.inst]
    split
    · rfl
    · rename_i ne
      have : i ≠ lo := fun e => ne (congrArg V.int e)
      simp only [List.length_cons] at h
      exact uniform_sound sat ok (by omega) (by omega)

/-- Two bound checks suffice even if no key comparison can be decided. -/
def common (c : Cube) (q : Sv) (xs : Entries) : Option Sv :=
  match xs with
  | [] => none
  | (k, v) :: rest =>
    match k.known c, q.form c with
    | some (.int lo), some a =>
      if c.entails ((Atom.const lo).sub a) && c.entails (a.sub (.const (lo + rest.length))) &&
          uniform c v lo xs then some v else none
    | _, _ => none

theorem common_sound {q v xs} (sat : c.Sat ρ) (h : common c q xs = some v) :
    find (q.inst ρ) (pairs ρ xs) = some (v.inst ρ) := by
  unfold common at h
  split at h <;> try contradiction
  rename_i k w rest
  split at h <;> try contradiction
  rename_i lo a _ ha
  split at h <;> try contradiction
  rename_i b
  cases h
  simp only [Bool.and_eq_true] at b
  have l := entails_sound sat b.1.1
  have u := entails_sound sat b.1.2
  simp only [Atom.Holds, sub_eval, const_eval] at l u
  rw [form_sound sat ha]
  exact uniform_sound sat b.2 (by omega) (by simp only [List.length_cons]; omega)

def project (c : Cube) (r : Read) : Sr :=
  match common c r.key r.map.order with
  | some v => .ok v
  | none => lookup c r.key r.map.order

theorem project_agrees {r : Read} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (orFault (r.inst ρ)) (project c r) := by
  rw [Read.inst, ← order_sound, project]
  split
  · rename_i v h
    rw [common_sound sat h]
    rfl
  · exact lookup_agrees sat

/-- Produce a selector without asserting that the selected slot exists. -/
def select (p : Prog) (c : Cube) (env : List Sv) : Nat → Core → Sx Read
  | n + 1, .op .get [m, k] => (evalMap p c env n m).bind fun a =>
    (sev p c n env k).bind fun q => .ok ⟨a, q⟩
  | _, _ => .need .stuck

def selected (ρ : Nat → V) (v : Res V) : Sx Read → Prop
  | .ok r => v = orFault (r.inst ρ)
  | .fault => v = .fault
  | .need _ => True

theorem select_agrees {p n e} {env : List Sv} (sat : c.Sat ρ) :
    selected ρ (eval p n (env.map (Sv.inst ρ)) e) (select p c env n e) := by
  unfold select
  split <;> try trivial
  rename_i n m k
  let ev := eval p n (env.map (Sv.inst ρ))
  change selected _ ((evals ev [m, k]).bind (apply .get)) _
  have a := evalMap_agrees (p := p) (n := n) (env := env) (e := m) sat
  have b := sev_agrees (p := p) (n := n) (env := env) (e := k) sat
  change Agrees _ (ev m) _ at a
  change Agrees _ (ev k) _ at b
  cases ha : evalMap p c env n m with
  | need => trivial
  | fault => rw [ha] at a; rw [evals_bind, show ev m = _ from a]; rfl
  | ok s =>
    rw [ha] at a
    simp only [evals_bind, show ev m = _ from a]
    cases hb : sev p c n env k with
    | need => trivial
    | fault => rw [hb] at b; simp only [show ev k = _ from b]; rfl
    | ok q => rw [hb] at b; simp only [show ev k = _ from b]; rfl

/-- Try the extension only when ordinary evaluation is undecided. If the
read is still conditional preserve the original split request. -/
def checked (p : Prog) (c : Cube) (n : Nat) (env : List Sv) (e : Core) : Sr :=
  match sev p c n env e with
  | .need w => match (select p c env n e).bind (project c) with
    | .need _ => .need w
    | r => r
  | r => r

theorem checked_agrees {p n e} {env : List Sv} (sat : c.Sat ρ) :
    Agrees (Sv.inst ρ) (eval p n (env.map (Sv.inst ρ)) e) (checked p c n env e) := by
  have h := select_agrees (p := p) (n := n) (env := env) (e := e) sat
  have hx : Agrees (Sv.inst ρ) (eval p n (env.map (Sv.inst ρ)) e)
      ((select p c env n e).bind (project c)) := by
    cases he : select p c env n e with
    | need => trivial
    | fault => rwa [he] at h
    | ok r => rw [he] at h; rw [show eval _ _ _ _ = _ from h]; exact project_agrees sat
  unfold checked
  split
  · split <;> first | trivial | exact hx
  · exact sev_agrees sat

/-- The experimental consumer handles a guarded constructor return. Its
fields are ordinary values or delayed maps. The result stays outside Sv. -/
inductive Field where
  | plain (v : Sv)
  | indexed (m : Map)

def Field.inst (ρ : Nat → V) : Field → V
  | .plain v => v.inst ρ
  | .indexed m => m.value ρ

def field (p : Prog) (c : Cube) (n : Nat) (env : List Sv) (e : Core) : Sx Field :=
  match e with
  | .op .put _ => (evalMap p c env n e).bind fun m => .ok (.indexed m)
  | _ => (checked p c n env e).bind fun s => .ok (.plain s)

private theorem wrap {α} {f : α → V} {v : Res V} {s : Sx α} {g : α → Field}
    (h : Agrees f v s) (eq : ∀ a, f a = (g a).inst ρ) :
    Agrees (Field.inst ρ) v (s.bind fun a => .ok (g a)) := by
  cases s with
  | need => trivial
  | fault => exact h
  | ok a => rw [show v = _ from h, eq]; rfl

theorem field_agrees {p n e} {env : List Sv} (sat : c.Sat ρ) :
    Agrees (Field.inst ρ) (eval p n (env.map (Sv.inst ρ)) e) (field p c n env e) := by
  unfold field
  split
  · exact wrap (g := Field.indexed) (evalMap_agrees sat) fun _ => rfl
  · exact wrap (g := Field.plain) (checked_agrees sat) fun _ => rfl

def fields (p : Prog) (c : Cube) (n : Nat) (env : List Sv) : List Core → Sx (List Field)
  | [] => .ok []
  | e :: es => (field p c n env e).bind fun v =>
    (fields p c n env es).bind fun vs => .ok (v :: vs)

theorem fields_agree {p n} {env : List Sv} (sat : c.Sat ρ) : ∀ {es},
    Agrees (List.map (Field.inst ρ)) (evals (eval p n (env.map (Sv.inst ρ))) es)
      (fields p c n env es)
  | [] => rfl
  | e :: es => by
    rw [evals_cons]
    exact (field_agrees (p := p) (n := n) (env := env) (e := e) sat).bind fun _ =>
      (fields_agree (p := p) (n := n) (env := env) (es := es) sat).bind fun _ => rfl

structure Record where
  tag : Nat
  args : List Field

def Record.inst (ρ : Nat → V) (s : Record) : V := .con s.tag (s.args.map (Field.inst ρ))

/-- n is the fuel of each field. With n + 3 at require the guard has n + 2
and the returned constructor n + 1. Only a proved enabled step is exported. -/
def step (p : Prog) (c : Cube) (n : Nat) (env : List Sv) : Act → Option Record
  | .require (.op o es) (.ret (.con t args)) => do
    let .ok b := (sEvals (checked p c (n + 1) env) es).bind (sapply c o) | none
    let .ok true := b.truth c | none
    let .ok fs := fields p c n env args | none
    some ⟨t, fs⟩
  | _ => none

theorem step_ok {p n a r} {env : List Sv} (sat : c.Sat ρ) (ok : step p c n env a = some r) :
    run p (n + 3) (env.map (Sv.inst ρ)) a = .done [r.inst ρ] false := by
  unfold step at ok
  split at ok <;> try contradiction
  rename_i o es t args
  split at ok <;> try contradiction
  rename_i b hb
  split at ok <;> try contradiction
  rename_i yes
  split at ok <;> try contradiction
  rename_i fs hf
  cases ok
  let vs := env.map (Sv.inst ρ)
  have guard : Agrees (Sv.inst ρ) ((evals (eval p (n + 1) vs) es).bind (apply o))
      ((sEvals (checked p c (n + 1) env) es).bind (sapply c o)) :=
    (evals_agrees (fun e => checked_agrees (p := p) (n := n + 1) (env := env) (e := e) sat)).bind fun _ => apply_agrees sat
  rw [hb] at guard
  have truth : (evals (eval p (n + 1) vs) es).bind (apply o) = .ok (.bool true) := by
    rw [show _ = Res.ok (b.inst ρ) from guard, truth_sound sat yes]
  have result := fields_agree (p := p) (n := n) (env := env) (es := args) sat
  rw [hf] at result
  change evals (eval p n vs) args = .ok (fs.map (Field.inst ρ)) at result
  change onBool ((evals (eval p (n + 1) vs) es).bind (apply o))
    (fun _ => Run.after ((evals (eval p n vs) args).bind fun xs => .ok (.con t xs))
      fun v => .done [v] false) (fun _ => .done [] false) (.done [] true) .gap = _
  rw [truth]
  simp only [onBool, result]
  rfl

end F0.V11.Sym.Keys
