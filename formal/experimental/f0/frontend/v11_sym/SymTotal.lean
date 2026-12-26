import SymSound

/-!
# Hypotheses, case splits and Booleans that never fail

A `Ctx` is a cube with the hypotheses in force. A `Hyp` says that a term gives a known Boolean at a
known fuel, in the model's table of functions or in the hint's. The two tables are never mixed.

A `Move` replaces a context by others that cover it (`open_sound`): one for each value of a cell, a
bound and its negation, a consequence of a hypothesis, or none at all if a hypothesis is false or the
facts have no solution. Every certificate splits cases through this one definition.

`Total` proves, conjunct by conjunct, that a term gives a Boolean on every assignment: some Boolean for a
guard, a given one for a predicate. Each rule follows `interp`: the parent has fuel `n + 1`, its parts
have `n`.
-/

namespace F0.V11.Sym
open SourceSem (Res Gap)

/-- The model's functions, those of the hint, or those that the step properties run on. The loader makes
the last from the same source, but it numbers the functions anew. -/
inductive Table where
  | model
  | hint
  | steps

def Table.same : Table → Table → Bool
  | .model, .model | .hint, .hint | .steps, .steps => true
  | _, _ => false

theorem table_same {a b : Table} (h : a.same b = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

abbrev Tables := Table → Prog

/-- `body` gives `value` at this fuel, over the same cells as the state under check. A guard that
failed is recorded as itself with `false`, not as a negation, which would need one more fuel. -/
structure Hyp where
  table : Table
  fuel : Nat
  env : List Sv
  body : Core
  value : Bool

def Hyp.Holds (T : Tables) (ρ : Nat → V) (h : Hyp) : Prop :=
  eval (T h.table) h.fuel (h.env.map (Sv.inst ρ)) h.body = .ok (.bool h.value)

def HypsHold (T : Tables) (ρ : Nat → V) (hs : List Hyp) : Prop := ∀ h ∈ hs, h.Holds T ρ

structure Ctx where
  cube : Cube
  hyps : List Hyp

structure Ctx.Valid (T : Tables) (ρ : Nat → V) (x : Ctx) : Prop where
  sat : x.cube.Sat ρ
  hyps : HypsHold T ρ x.hyps

/-- A hypothesis is in scope for what is checked below this point, and nowhere else. -/
def Ctx.assume (x : Ctx) (h : Hyp) : Ctx := { x with hyps := h :: x.hyps }

theorem valid_assume {T ρ} {x : Ctx} {h} (v : x.Valid T ρ) (holds : h.Holds T ρ) :
    (x.assume h).Valid T ρ :=
  ⟨v.sat, fun g m => (List.mem_cons.mp m).elim (fun e => e ▸ holds) (v.hyps g)⟩

theorem nth_mem {α} {xs : List α} {i x} (h : nth xs i = some x) : x ∈ xs := by
  rw [nth_get] at h; exact List.mem_of_getElem? h

/-! ## Reading a hypothesis -/

/-- The term faults here, or gives the other Boolean. -/
def Hyp.refuted (T : Tables) (c : Cube) (h : Hyp) : Bool :=
  match (sev (T h.table) c h.fuel h.env h.body).bind (Sv.truth c) with
  | .fault => true
  | .ok b => !beqBool b h.value
  | .need _ => false

theorem refuted_sound {T c ρ} {h : Hyp} (sat : c.Sat ρ) (r : h.refuted T c = true) :
    ¬ h.Holds T ρ := by
  intro holds
  have one := truth_cases sat
    (sev_agrees (p := T h.table) (n := h.fuel) (env := h.env) (e := h.body) sat)
  unfold Hyp.Holds at holds
  unfold Hyp.refuted at r
  rw [holds] at one
  split at r
  · rename_i e; rw [e] at one; cases one
  · rename_i b e
    rw [e] at one
    have : h.value = b := by injection one with x; injection x
    simp [this, beqBool_iff.mpr rfl] at r
  · cases r

/-- Is this the literal `b`? -/
def isLit (b : Bool) : Core → Bool
  | .lit (.bool x) => beqBool x b
  | _ => false

theorem isLit_eval {p n env b e v} (h : isLit b e = true) (r : eval p n env e = .ok v) : v = .bool b := by
  unfold isLit at h
  split at h
  · cases n with
    | zero => cases r
    | succ n => cases r; rw [beqBool_iff.mp h]
  · cases h

/-- A consequence of a hypothesis, one step into its term. A conjunction that holds gives both
parts, a disjunction or implication that fails gives both of its own, and a quantifier with a known
domain gives each instance. `at_` says which. -/
def Hyp.part (T : Tables) (c : Cube) (h : Hyp) (at_ : Nat) : Option Hyp :=
  match h.fuel with
  | 0 => none
  | n + 1 =>
    let ev := sev (T h.table) c n h.env
    match h.body with
    | .op .not [e] => some { h with fuel := n, body := e, value := !h.value }
    | .call f args => match sEvals ev args, nth (T h.table).funcs f with
      | .ok ss, some b => some { h with fuel := n, env := sFrame ss [], body := b }
      | _, _ => none
    | .let_ a b => match ev a with
      | .ok s => some { h with fuel := n, env := s :: h.env, body := b }
      | _ => none
    | .ite i t e =>
      if isLit (!h.value) e then match at_ with
        | 0 => some { h with fuel := n, body := i, value := true }
        | _ => some { h with fuel := n, body := t }
      else if isLit (!h.value) t then match at_ with
        | 0 => some { h with fuel := n, body := i, value := false }
        | _ => some { h with fuel := n, body := e }
      else match (ev i).bind (Sv.truth c) with
        | .ok true => some { h with fuel := n, body := t }
        | .ok false => some { h with fuel := n, body := e }
        | _ => none
    | .all d b => match h.value, sElements c (ev d) with
      | true, .ok ss => match nth ss at_ with
        | some s => some { h with fuel := n, env := s :: h.env, body := b }
        | none => none
      | _, _ => none
    | .exists_ d b => match h.value, sElements c (ev d) with
      | false, .ok ss => match nth ss at_ with
        | some s => some { h with fuel := n, env := s :: h.env, body := b }
        | none => none
      | _, _ => none
    | _ => none

/-- A quantifier that ran to its end found the same Boolean at every element. -/
theorem quant_all {all} {f : V → Res V} : ∀ {vs}, quant all f vs = .ok (.bool all) →
    ∀ v ∈ vs, f v = .ok (.bool all)
  | [], _, _, m => by cases m
  | w :: vs, h, v, m => by
    unfold quant at h
    split at h <;> try contradiction
    rename_i b e
    have same : b = all := by cases all <;> cases b <;> simp_all
    subst same
    have rest : quant b f vs = .ok (.bool b) := by cases b <;> exact h
    rcases List.mem_cons.mp m with rfl | m
    · exact e
    · exact quant_all rest v m

theorem not_lit {b : Bool} : ¬ (V.bool b = .bool !b) := by cases b <;> simp

theorem onBool_ok {r : Res V} {yes no : Unit → Res V} {v}
    (h : onBool r yes no .fault .gap = .ok v) :
    r = .ok (.bool true) ∧ yes () = .ok v ∨ r = .ok (.bool false) ∧ no () = .ok v := by
  unfold onBool at h
  split at h <;> first | contradiction | simp_all

theorem part_sound {T c ρ} {h g : Hyp} {i} (sat : c.Sat ρ) (e : h.part T c i = some g)
    (holds : h.Holds T ρ) : g.Holds T ρ := by
  obtain ⟨tb, fuel, env, body, value⟩ := h
  unfold Hyp.part at e
  cases fuel with
  | zero => cases e
  | succ n =>
    have ev : ∀ a, Agrees (Sv.inst ρ) (eval (T tb) n (env.map (Sv.inst ρ)) a) (sev (T tb) c n env a) :=
      fun _ => sev_agrees sat
    simp only [Hyp.Holds] at holds ⊢
    change evalStep (T tb) (interp (T tb) n) _ body = _ at holds
    cases body with
    | op o args =>
      dsimp only at e
      split at e <;> try contradiction
      rename_i a k
      cases k
      cases e
      change (evals (eval (T tb) n _) [a]).bind _ = _ at holds
      simp only [evals] at holds
      cases k : eval (T tb) n (env.map (Sv.inst ρ)) a with
      | ok v =>
        rw [k] at holds
        cases v with
        | bool b =>
          have : (!b) = value := by injection holds with x; injection x
          rw [← this, Bool.not_not]
        | _ => cases holds
      | _ => rw [k] at holds; cases holds
    | call f args =>
      dsimp only at e
      split at e <;> cases e
      rename_i ss b vals found
      have a' := evals_agrees ev (es := args)
      rw [vals] at a'
      change (evals (eval (T tb) n _) args).bind _ = _ at holds
      rw [show evals _ _ = _ from a'] at holds
      simp only [Res.bind, found] at holds
      rw [show ([] : List V) = insts ρ [] from rfl, frame_insts, insts_map] at holds
      exact holds
    | let_ a b =>
      dsimp only at e
      split at e <;> cases e
      rename_i s k
      have a' := ev a
      rw [k] at a'
      change (eval (T tb) n _ a).bind _ = _ at holds
      rw [show eval _ _ _ _ = _ from a'] at holds
      exact holds
    | ite i' t' e' =>
      dsimp only at e
      change onBool (eval (T tb) n _ i') (fun _ => eval (T tb) n _ t') (fun _ => eval (T tb) n _ e')
        _ _ = _ at holds
      have two := onBool_ok holds
      split at e
      · rename_i l
        have yes : eval (T tb) n (env.map (Sv.inst ρ)) i' = .ok (.bool true) ∧
            eval (T tb) n (env.map (Sv.inst ρ)) t' = .ok (.bool value) := by
          rcases two with two | ⟨_, two⟩
          · exact two
          · exact absurd (isLit_eval l two) not_lit
        split at e <;> cases e
        · exact yes.1
        · exact yes.2
      · split at e
        · rename_i l
          have no : eval (T tb) n (env.map (Sv.inst ρ)) i' = .ok (.bool false) ∧
              eval (T tb) n (env.map (Sv.inst ρ)) e' = .ok (.bool value) := by
            rcases two with ⟨_, two⟩ | two
            · exact absurd (isLit_eval l two) not_lit
            · exact two
          split at e <;> cases e
          · exact no.1
          · exact no.2
        · have one := truth_cases sat (ev i')
          split at e <;> cases e
          · rename_i k
            rw [k] at one
            rcases two with ⟨_, two⟩ | ⟨two, _⟩
            · exact two
            · simp only at one; rw [one] at two; cases two
          · rename_i k
            rw [k] at one
            rcases two with ⟨two, _⟩ | ⟨_, two⟩
            · simp only at one; rw [one] at two; cases two
            · exact two
    | all d b =>
      dsimp only at e
      split at e <;> try contradiction
      rename_i ss k
      split at e <;> cases e
      rename_i s m
      have d' := elements_agrees sat (ev d)
      rw [k] at d'
      change (elements (eval (T tb) n _ d)).bind _ = _ at holds
      rw [show elements _ = _ from d'] at holds
      exact quant_all holds _ (by rw [insts_map]; exact List.mem_map_of_mem (nth_mem m))
    | exists_ d b =>
      dsimp only at e
      split at e <;> try contradiction
      rename_i ss k
      split at e <;> cases e
      rename_i s m
      have d' := elements_agrees sat (ev d)
      rw [k] at d'
      change (elements (eval (T tb) n _ d)).bind _ = _ at holds
      rw [show elements _ = _ from d'] at holds
      exact quant_all holds _ (by rw [insts_map]; exact List.mem_map_of_mem (nth_mem m))
    | _ => cases e

/-! ## Moves -/

inductive Move where
  /-- One case for each value of a finite domain, in order. For a mark that is `true` and then `false`. -/
  | split (cell : Nat)
  /-- The form is at most 0, or it is at least 1. -/
  | ask (a : Atom)
  /-- A hypothesis is false or faults here, so there is no case. -/
  | vacuous (hyp : Nat)
  /-- The facts have no solution, so there is no case. -/
  | absurd (weights : List Nat)
  /-- Assume a consequence of a hypothesis. -/
  | part (hyp : Nat) (at_ : Nat)
  /-- An integer cell that the facts keep from `lo` up to `lo + n`, one case for each value. This is for
  operators that have no rule on a linear form, such as a remainder. -/
  | pin (cell : Nat) (lo : Int) (n : Nat)

def Cube.know (c : Cube) (a : Atom) : Cube := { c with facts := a :: c.facts }

/-- The contexts that a move leaves to check. `none` refuses the move. -/
def Move.open (T : Tables) (x : Ctx) : Move → Option (List Ctx)
  | .split i => match x.cube.casesOf i with
    | some ds => some (ds.map fun d => { x with cube := d.2 })
    | none => none
  | .ask a => if x.cube.terms a.ts then
      some [{ x with cube := x.cube.know a }, { x with cube := x.cube.know a.neg }] else none
  | .vacuous i => match nth x.hyps i with
    | some h => if h.refuted T x.cube then some [] else none
    | none => none
  | .absurd ws => if x.cube.refutes ws then some [] else none
  | .part i j => match nth x.hyps i with
    | some h => match h.part T x.cube j with
      | some g => some [x.assume g]
      | none => none
    | none => none
  | .pin i lo n => match nth x.cube.doms i with
    | some .int => if x.cube.entails ⟨lo, [(-1, i)]⟩ && x.cube.entails ⟨1 - (lo + Int.ofNat n), [(1, i)]⟩ then
        some ((List.range n).map fun k => { x with cube := x.cube.fix i (.int (lo + Int.ofNat k)) }) else none
    | _ => none

theorem sat_know {c : Cube} {ρ a} (sat : c.Sat ρ) (h : a.Holds ρ) : (c.know a).Sat ρ :=
  ⟨sat.1, fun b m => (List.mem_cons.mp m).elim (fun e => e ▸ h) (sat.2 b)⟩

/-- An integer cell with both bounds has one of the values between them. -/
theorem pin_value {c : Cube} {ρ i lo n} (sat : c.Sat ρ) (d : nth c.doms i = some .int)
    (low : c.entails ⟨lo, [(-1, i)]⟩ = true) (high : c.entails ⟨1 - (lo + Int.ofNat n), [(1, i)]⟩ = true) :
    ∃ k ∈ List.range n, ρ i = .int (lo + Int.ofNat k) := by
  obtain ⟨z, e⟩ := sat.1 i _ d
  have a := entails_sound sat low
  have b := entails_sound sat high
  simp only [Atom.Holds, Atom.eval, tsum, e, num] at a b
  refine ⟨(z - lo).toNat, List.mem_range.mpr ?_, ?_⟩
  · simp only [Int.ofNat_eq_natCast] at b
    omega
  · rw [e]
    congr 1
    simp only [Int.ofNat_eq_natCast]
    omega

/-- The cases of a move cover the context it was made in. -/
theorem open_sound {T ρ} {x : Ctx} {m : Move} {xs} (h : m.open T x = some xs) (v : x.Valid T ρ) :
    ∃ y ∈ xs, y.Valid T ρ := by
  cases m with
  | split i =>
    simp only [Move.open] at h
    split at h <;> cases h
    rename_i ds e
    obtain ⟨d, m⟩ := casesOf_has v.sat e
    exact ⟨_, List.mem_map_of_mem m, casesOf_sat v.sat e m, v.hyps⟩
  | ask a =>
    simp only [Move.open] at h
    split at h <;> cases h
    by_cases k : a.Holds ρ
    · exact ⟨_, List.mem_cons_self, sat_know v.sat k, v.hyps⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, sat_know v.sat (neg_holds.mpr k), v.hyps⟩
  | vacuous i =>
    simp only [Move.open] at h
    split at h <;> try contradiction
    rename_i g e
    split at h <;> cases h
    rename_i r
    exact absurd (v.hyps g (nth_mem e)) (refuted_sound v.sat r)
  | «absurd» ws =>
    simp only [Move.open] at h
    split at h <;> cases h
    rename_i r
    exact absurd v.sat (farkas r)
  | part i j =>
    simp only [Move.open] at h
    split at h <;> try contradiction
    rename_i g e
    split at h <;> cases h
    rename_i k
    exact ⟨_, List.mem_cons_self, valid_assume v (part_sound v.sat k (v.hyps g (nth_mem e)))⟩
  | pin i lo n =>
    simp only [Move.open] at h
    split at h <;> try contradiction
    rename_i d
    split at h <;> cases h
    rename_i b
    simp only [Bool.and_eq_true] at b
    obtain ⟨k, m, e⟩ := pin_value v.sat d b.1 b.2
    exact ⟨_, List.mem_map_of_mem m, e ▸ sat_fix v.sat, v.hyps⟩

/-- One certificate for each case, and none left over. -/
def zipAll {α β} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && zipAll f as bs
  | _, _ => false

theorem zipAll_mem {α β} {f : α → β → Bool} : ∀ {as bs}, zipAll f as bs = true → ∀ a ∈ as,
    ∃ b, f a b = true
  | [], _, _, _, m => by cases m
  | _ :: _, [], h, _, _ => by cases h
  | x :: as, y :: bs, h, a, m => by
    simp only [zipAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨y, h.1⟩
    · exact zipAll_mem h.2 a m

/-- A tree of cases. -/
inductive Case (α : Type) where
  | leaf (a : α)
  | move (m : Move) (kids : List (Case α))

/-- The depth to which a certificate is followed. -/
def deep : Nat := 4096

def Case.check {α} (T : Tables) (f : Ctx → α → Bool) : Nat → Ctx → Case α → Bool
  | 0, _, _ => false
  | k + 1, x, t => match t with
    | .leaf a => f x a
    | .move m kids => match m.open T x with
      | some xs => zipAll (Case.check T f k) xs kids
      | none => false

theorem case_sound {α} {T : Tables} {f : Ctx → α → Bool} {ρ} {P : Prop}
    (leaf : ∀ x a, x.Valid T ρ → f x a = true → P) :
    ∀ {k x t}, x.Valid T ρ → Case.check T f k x t = true → P
  | 0, _, _, _, h => by cases h
  | k + 1, x, .leaf a, v, h => leaf x a v h
  | k + 1, x, .move m kids, v, h => by
    simp only [Case.check] at h
    split at h
    · rename_i xs e
      obtain ⟨y, m, v'⟩ := open_sound e v
      obtain ⟨t, h⟩ := zipAll_mem h y m
      exact case_sound leaf v' h
    · cases h

/-! ## Totality -/

/-- Is this Boolean one that is wanted? With `none` either is. -/
def allows : Option Bool → Bool → Bool
  | none, _ => true
  | some a, b => beqBool a b

/-- In this context the term gives a Boolean on every assignment, and one that is wanted: no fault and
no gap. -/
def TotalBool (T : Tables) (tb : Table) (want : Option Bool) (x : Ctx) (n : Nat) (env : List Sv)
    (e : Core) : Prop :=
  ∀ ρ, x.Valid T ρ → ∃ b, eval (T tb) n (env.map (Sv.inst ρ)) e = .ok (.bool b) ∧ allows want b = true

/-- One constructor for each way `interp` can go into a term. -/
inductive Total where
  /-- The evaluator gives a Boolean here. -/
  | leaf
  | move (m : Move) (kids : List Total)
  /-- `!e` -/
  | flip (a : Total)
  /-- `yes` may assume the condition, and `no` that it is false. -/
  | cond (i yes no : Total)
  /-- The condition is shown to be `b`, so only that branch is left. It proves a conjunction part by
  part, at the sum of their costs. -/
  | know (b : Bool) (i kept : Total)
  /-- `all` or `exists` over a known domain, with the same Boolean wanted of every element. -/
  | each (ts : List Total)
  | let_ (body : Total)
  | call (body : Total)
  | match_ (arm : Total)

def isBool : V → Bool
  | .bool _ => true
  | _ => false

/-- A Boolean, known or not. -/
def Sv.boolean (c : Cube) (s : Sv) : Bool :=
  match s.head c with
  | .val v => isBool v
  | .cell i => match nth c.doms i with
    | some (.fin vs) => vs.all isBool
    | some (.mark ..) => true
    | _ => false
  | _ => false

theorem isBool_iff {v} : isBool v = true ↔ ∃ b, v = .bool b := by cases v <;> simp [isBool]

theorem boolean_sound {c : Cube} {ρ s} (sat : c.Sat ρ) (h : Sv.boolean c s = true) :
    ∃ b, s.inst ρ = .bool b := by
  rw [← head_inst sat]
  unfold Sv.boolean at h
  split at h
  · rename_i e; rw [e]; exact isBool_iff.mp h
  · rename_i i e
    split at h
    · rename_i vs d
      rw [e]
      exact isBool_iff.mp (List.all_eq_true.mp h _ (sat.1 i _ d))
    · rename_i d
      rw [e]
      exact ⟨_, sat.1 i _ d⟩
    · cases h
  · cases h

/-- The term is a Boolean, and the wanted one if one is wanted. -/
def Sv.wanted (c : Cube) (s : Sv) : Option Bool → Bool
  | none => s.boolean c
  | some a => match s.known c with
    | some (.bool b) => beqBool a b
    | _ => false

theorem wanted_sound {c : Cube} {ρ s want} (sat : c.Sat ρ) (h : Sv.wanted c s want = true) :
    ∃ b, s.inst ρ = .bool b ∧ allows want b = true := by
  cases want with
  | none =>
    obtain ⟨b, e⟩ := boolean_sound sat h
    exact ⟨b, e, rfl⟩
  | some a =>
    simp only [Sv.wanted] at h
    split at h
    · rename_i e; exact ⟨_, known_sound sat e, h⟩
    · cases h

/-- The branch that a condition of this value leads to. -/
def branch (b : Bool) (yes no : Core) : Core := match b with
  | true => yes
  | false => no

def Total.check (T : Tables) (tb : Table) : Nat → Option Bool → Ctx → Nat → List Sv → Core → Total → Bool
  | 0, _, _, _, _, _, _ => false
  | k + 1, want, x, n, env, e, t => match t with
    | .leaf => match sev (T tb) x.cube n env e with
      | .ok s => s.wanted x.cube want
      | _ => false
    | .move m kids => match m.open T x with
      | some xs => zipAll (fun y t => Total.check T tb k want y n env e t) xs kids
      | none => false
    | t => match n with
      | 0 => false
      | n + 1 => match t, e with
        | .flip a, .op .not [e] => Total.check T tb k (want.map (!·)) x n env e a
        | .cond i yes no, .ite c a b => Total.check T tb k none x n env c i &&
            (Total.check T tb k want (x.assume ⟨tb, n, env, c, true⟩) n env a yes &&
              Total.check T tb k want (x.assume ⟨tb, n, env, c, false⟩) n env b no)
        | .know r i kept, .ite c a b => Total.check T tb k (some r) x n env c i &&
            Total.check T tb k want (x.assume ⟨tb, n, env, c, r⟩) n env (branch r a b) kept
        | .each ts, .all d b => allows want true && match sElements x.cube (sev (T tb) x.cube n env d) with
          | .ok ss => zipAll (fun s t => Total.check T tb k want x n (s :: env) b t) ss ts
          | _ => false
        | .each ts, .exists_ d b => allows want false && match sElements x.cube (sev (T tb) x.cube n env d) with
          | .ok ss => zipAll (fun s t => Total.check T tb k want x n (s :: env) b t) ss ts
          | _ => false
        | .let_ t, .let_ a b => match sev (T tb) x.cube n env a with
          | .ok s => Total.check T tb k want x n (s :: env) b t
          | _ => false
        | .call t, .call f args =>
          match sEvals (sev (T tb) x.cube n env) args, nth (T tb).funcs f with
          | .ok ss, some b => Total.check T tb k want x n (sFrame ss []) b t
          | _, _ => false
        | .match_ t, .match_ e arms => match sev (T tb) x.cube n env e with
          | .ok s => match sSelect x.cube (sev (T tb) x.cube n) s env arms with
            | .ok (some (env', b)) => Total.check T tb k want x n env' b t
            | _ => false
          | _ => false
        | _, _ => false

section
variable {T : Tables} {tb : Table} {want : Option Bool} {x : Ctx} {n : Nat} {env : List Sv}

theorem total_flip {e} (h : TotalBool T tb (want.map (!·)) x n env e) :
    TotalBool T tb want x (n + 1) env (.op .not [e]) := by
  intro ρ v
  obtain ⟨b, h, w⟩ := h ρ v
  refine ⟨!b, ?_, by cases want with
    | none => rfl
    | some a => cases a <;> cases b <;> first | rfl | cases w⟩
  change (evals (eval (T tb) n _) [e]).bind _ = _
  simp only [evals, h]; rfl

/-- The condition is recorded as it was evaluated: the same term, at `n`. -/
theorem total_ite {c a b} (cond : TotalBool T tb none x n env c)
    (yes : TotalBool T tb want (x.assume ⟨tb, n, env, c, true⟩) n env a)
    (no : TotalBool T tb want (x.assume ⟨tb, n, env, c, false⟩) n env b) :
    TotalBool T tb want x (n + 1) env (.ite c a b) := by
  intro ρ v
  obtain ⟨r, h, _⟩ := cond ρ v
  change ∃ r, onBool (eval (T tb) n _ c) (fun _ => eval (T tb) n _ a)
    (fun _ => eval (T tb) n _ b) _ _ = _ ∧ _
  rw [h]
  cases r with
  | true => exact yes ρ (valid_assume v h)
  | false => exact no ρ (valid_assume v h)

theorem total_know {c a b r} (cond : TotalBool T tb (some r) x n env c)
    (kept : TotalBool T tb want (x.assume ⟨tb, n, env, c, r⟩) n env (branch r a b)) :
    TotalBool T tb want x (n + 1) env (.ite c a b) := by
  intro ρ v
  obtain ⟨q, h, w⟩ := cond ρ v
  cases beqBool_iff.mp w
  change ∃ q, onBool (eval (T tb) n _ c) (fun _ => eval (T tb) n _ a)
    (fun _ => eval (T tb) n _ b) _ _ = _ ∧ _
  rw [h]
  cases r with
  | true => exact kept ρ (valid_assume v h)
  | false => exact kept ρ (valid_assume v h)

theorem quant_total {all} {f : V → Res V} (last : allows want all = true) : ∀ {vs},
    (∀ v ∈ vs, ∃ b, f v = .ok (.bool b) ∧ allows want b = true) →
    ∃ b, quant all f vs = .ok (.bool b) ∧ allows want b = true
  | [], _ => ⟨all, rfl, last⟩
  | v :: vs, h => by
    obtain ⟨b, e, w⟩ := h v List.mem_cons_self
    have rest := quant_total (all := all) last (vs := vs) fun w m => h w (List.mem_cons_of_mem _ m)
    simp only [quant, e]
    cases all <;> cases b <;> first | exact rest | exact ⟨_, rfl, w⟩

theorem total_each {d b ss} (dom : sElements x.cube (sev (T tb) x.cube n env d) = .ok ss)
    (each : ∀ s ∈ ss, TotalBool T tb want x n (s :: env) b) :
    (allows want true = true → TotalBool T tb want x (n + 1) env (.all d b)) ∧
      (allows want false = true → TotalBool T tb want x (n + 1) env (.exists_ d b)) := by
  have go : ∀ all, allows want all = true → ∀ ρ, x.Valid T ρ → ∃ r, (elements (eval (T tb) n (env.map (Sv.inst ρ)) d)).bind
      (quant all fun v => eval (T tb) n (v :: env.map (Sv.inst ρ)) b) = .ok (.bool r) ∧ allows want r = true := by
    intro all last ρ v
    have d' := elements_agrees v.sat (sev_agrees (p := T tb) (n := n) (env := env) (e := d) v.sat)
    rw [dom] at d'
    rw [show elements _ = _ from d']
    refine quant_total last fun w m => ?_
    rw [insts_map] at m
    obtain ⟨s, inside, rfl⟩ := List.mem_map.mp m
    exact each s inside ρ v
  exact ⟨go true, go false⟩

theorem total_let {a b s} (val : sev (T tb) x.cube n env a = .ok s)
    (body : TotalBool T tb want x n (s :: env) b) : TotalBool T tb want x (n + 1) env (.let_ a b) := by
  intro ρ v
  change ∃ r, (eval (T tb) n _ a).bind _ = _ ∧ _
  rw [sev_ok v.sat val]
  exact body ρ v

theorem total_call {f args ss b} (vals : sEvals (sev (T tb) x.cube n env) args = .ok ss)
    (found : nth (T tb).funcs f = some b) (body : TotalBool T tb want x n (sFrame ss []) b) :
    TotalBool T tb want x (n + 1) env (.call f args) := by
  intro ρ v
  have a' := evals_agrees (es := args)
    fun e => sev_agrees (p := T tb) (n := n) (env := env) (e := e) v.sat
  rw [vals] at a'
  change ∃ r, (evals (eval (T tb) n _) args).bind _ = _ ∧ _
  rw [show evals _ _ = _ from a']
  simp only [Res.bind, found]
  rw [show ([] : List V) = insts ρ [] from rfl, frame_insts, insts_map]
  exact body ρ v

theorem total_match {e arms s env' b} (val : sev (T tb) x.cube n env e = .ok s)
    (arm : sSelect x.cube (sev (T tb) x.cube n) s env arms = .ok (some (env', b)))
    (body : TotalBool T tb want x n env' b) : TotalBool T tb want x (n + 1) env (.match_ e arms) := by
  intro ρ v
  have a' := select_agrees (β := Core) (f := eval (T tb) n) v.sat (mirror v.sat n).ev
    (s := s) (env := env) (arms := arms)
  rw [show sSelect x.cube (sinterp (T tb) x.cube n).ev s env arms = _ from arm] at a'
  change ∃ r, (eval (T tb) n _ e).bind _ = _ ∧ _
  rw [sev_ok v.sat val]
  simp only [Res.bind]
  change ∃ r, (select (eval (T tb) n) _ _ arms).bind _ = _ ∧ _
  rw [← insts_map, show select _ _ _ _ = _ from a']
  simp only [armOf, Option.map_some, Res.bind]
  rw [insts_map]
  exact body ρ v
end

theorem total_sound {T : Tables} {tb : Table} : ∀ {k want x n env e t},
    Total.check T tb k want x n env e t = true → TotalBool T tb want x n env e
  | 0, _, _, _, _, _, _, h => by cases h
  | k + 1, want, x, n, env, e, t, h => by
    unfold Total.check at h
    split at h
    · split at h
      · rename_i s r
        intro ρ v
        obtain ⟨b, e, w⟩ := wanted_sound v.sat h
        exact ⟨b, by rw [sev_ok v.sat r, e], w⟩
      · cases h
    · split at h
      · rename_i xs r
        intro ρ v
        obtain ⟨y, m, v'⟩ := open_sound r v
        obtain ⟨t, h⟩ := zipAll_mem h y m
        exact total_sound h ρ v'
      · cases h
    · split at h
      · cases h
      · split at h
        · exact total_flip (total_sound h)
        · simp only [Bool.and_eq_true] at h
          exact total_ite (total_sound h.1) (total_sound h.2.1) (total_sound h.2.2)
        · simp only [Bool.and_eq_true] at h
          exact total_know (total_sound h.1) (total_sound h.2)
        · simp only [Bool.and_eq_true] at h
          obtain ⟨last, h⟩ := h
          split at h
          · rename_i d
            exact (total_each d fun s m => (zipAll_mem h s m).elim fun _ h => total_sound h).1 last
          · cases h
        · simp only [Bool.and_eq_true] at h
          obtain ⟨last, h⟩ := h
          split at h
          · rename_i d
            exact (total_each d fun s m => (zipAll_mem h s m).elim fun _ h => total_sound h).2 last
          · cases h
        · split at h
          · rename_i r; exact total_let r (total_sound h)
          · cases h
        · split at h
          · rename_i r f; exact total_call r f (total_sound h)
          · cases h
        · split at h
          · rename_i r
            split at h
            · rename_i a; exact total_match r a (total_sound h)
            · cases h
          · cases h
        · cases h

def comparable (ev : Core → Sr) (a b : Core) : Bool :=
  match ev a, ev b with
  | .ok _, .ok _ => true
  | _, _ => false

theorem comparable_sound {T : Tables} {x : Ctx} {n env a b}
    (h : comparable (sev (T .model) x.cube n env) a b = true) :
    TotalBool T .model none x (n + 1) env (.op .eq [a, b]) ∧
    TotalBool T .model none x (n + 1) env (.op .ne [a, b]) := by
  unfold comparable at h
  split at h <;> try contradiction
  rename_i r s u w
  constructor <;> intro ρ v
  · refine ⟨(r.inst ρ).same (s.inst ρ), ?_, rfl⟩
    change (evals (eval (T .model) n _) [a, b]).bind _ = _
    simp only [evals, sev_ok v.sat u, sev_ok v.sat w]; rfl
  · refine ⟨!(r.inst ρ).same (s.inst ρ), ?_, rfl⟩
    change (evals (eval (T .model) n _) [a, b]).bind _ = _
    simp only [evals, sev_ok v.sat u, sev_ok v.sat w]; rfl

/-- A Boolean result is enough when tabulating a map. Check both arms of a conditional
and compare only the definedness of the operands of equality. No decision about the
result of the comparison, or the truth of the condition, escapes into the next row. Leave recursive calls to
the ordinary evaluator, since this check also visits branches that may be unreachable. -/
def boolResult (T : Tables) : List Nat → Ctx → Nat → List Sv → Core → Bool
  | _, _, 0, _, _ => false
  | calls, x, n + 1, env, e =>
    let ev := sev (T .model) x.cube n env
    match e with
    | .ite c a b => boolResult T calls x n env c &&
        (boolResult T calls (x.assume ⟨.model, n, env, c, true⟩) n env a &&
         boolResult T calls (x.assume ⟨.model, n, env, c, false⟩) n env b)
    | .op .not [a] => boolResult T calls x n env a
    | .op .eq [a, b] | .op .ne [a, b] => comparable ev a b
    | .let_ a b => match ev a with
      | .ok s => boolResult T calls x n (s :: env) b
      | _ => false
    | .call f args => match sEvals ev args, nth (T .model).funcs f with
      | .ok ss, some b => !calls.contains f && boolResult T (f :: calls) x n (sFrame ss []) b
      | _, _ => false
    | _ => Total.check T .model 1 none x (n + 1) env e .leaf

theorem boolResult_sound {T} : ∀ {calls x n env e}, boolResult T calls x n env e = true →
    TotalBool T .model none x n env e
  | _, _, 0, _, _, h => by cases h
  | calls, x, n + 1, env, e, h => by
    simp only [boolResult] at h
    split at h
    · simp only [Bool.and_eq_true] at h
      exact total_ite (boolResult_sound h.1) (boolResult_sound h.2.1) (boolResult_sound h.2.2)
    · exact total_flip (boolResult_sound h)
    · exact (comparable_sound h).1
    · exact (comparable_sound h).2
    · split at h <;> try contradiction
      rename_i val
      exact total_let val (boolResult_sound h)
    · split at h <;> try contradiction
      rename_i vals found
      simp only [Bool.and_eq_true] at h
      exact total_call vals found (boolResult_sound h.2)
    · exact total_sound h

end F0.V11.Sym
