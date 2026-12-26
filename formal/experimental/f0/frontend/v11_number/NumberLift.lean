import V11Elab
import SymSound

/-!
# One program for every value of a number

The reader writes the value of a constant into the program and computes with it at once. So each value gives a program
of its own. A lifted program is one program for all of them: each function and action takes the number as one more
argument, before the others. That puts it at the bottom of the locals, so no other local moves.

`dropC` writes a value into a lifted term, and folds what the reader folds. It also checks what `sim` needs: every local
is in scope, every call passes the number on with as many arguments as the callee has, and a pattern binds a known
number of locals. `sim` says that the program for a value does what the lifted program does when it is given that value.
Where the lifted program has a gap it says nothing.
-/

namespace F0.V11.Number
open SourceSem (Res Gap)
open F0.V11.Sym (More MoreRun)

/-! ## Writing a value into a term -/

def dropAll {α β} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => match f x, dropAll f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

/-- How many locals a list of patterns binds. -/
def bindsAll (f : Pat → Option Nat) : List Pat → Option Nat
  | [] => some 0
  | p :: ps => match f p, bindsAll f ps with
    | some a, some b => some (a + b)
    | _, _ => none

/-- Alternatives must agree. -/
def bindsSame (f : Pat → Option Nat) : List Pat → Option Nat
  | [] => none
  | [p] => f p
  | p :: ps => match f p, bindsSame f ps with
    | some a, some b => if Nat.beq a b then some a else none
    | _, _ => none

def binds : Nat → Pat → Option Nat
  | 0, _ => none
  | k + 1, p => match p with
    | .wild | .lit _ => some 0
    | .bind => some 1
    | .con _ ps => bindsAll (binds k) ps
    | .or ps => bindsSame (binds k) ps

/-- The reader folds an operator when its last argument becomes a literal. One that it left alone was a fault. -/
def folding (es : List Core) (raw folded : Core) : Core := match literals es with
  | some _ => raw
  | none => folded

/-- What `coerce` makes of a value where a `Nat` is declared. -/
def mkStore (t : Ty) (e : Core) : Core := match t, e with
  | .nat, .lit (.int z) => if isNeg z then .store t e else e
  | _, _ => .store t e

/-- How many arguments the functions and the actions have, without the number. -/
structure Arity where
  funcs : List Nat
  acts : List Nat

/-- The arguments of a call after the number, which has to come first. -/
def passed (d : Nat) (want : Option Nat) : List Core → Option (List Core)
  | .var j :: es => match want with
    | some w => if Nat.beq j d && Nat.beq es.length w then some es else none
    | none => none
  | _ => none

def dropArm {β γ} (g : Nat → Core → Option Core) (b : Nat → β → Option γ) (d : Nat) :
    Pat × Option Core × β → Option (Pat × Option Core × γ)
  | (p, c, x) => match binds patDepth p with
    | none => none
    | some m => match b (d + m) x with
      | none => none
      | some y => match c with
        | none => some (p, none, y)
        | some c => match g (d + m) c with
          | some c => some (p, some c, y)
          | none => none

mutual
/-- The term for the value `n`, below `d` locals. The number is local `d`. -/
def dropC (n : Int) (ar : Arity) : Nat → Nat → Core → Option Core
  | 0, _, _ => none
  | k + 1, d, e => match e with
    | .lit v => some (.lit v)
    | .var i => if Nat.blt i d then some (.var i) else if Nat.beq i d then some (.lit (.int n)) else none
    | .op o es => (dropAll (dropC n ar k d) es).map fun fs => folding es (.op o fs) (mkOp o fs)
    | .con i es => (dropAll (dropC n ar k d) es).map fun fs => folding es (.con i fs) (mkCon i fs)
    | .list es => (dropAll (dropC n ar k d) es).map fun fs => folding es (.list fs) (mkList fs)
    | .ite a b c => match dropC n ar k d a, dropC n ar k d b, dropC n ar k d c with
      | some a, some b, some c => some (.ite a b c)
      | _, _, _ => none
    | .let_ a b => match dropC n ar k d a, dropC n ar k (d + 1) b with
      | some a, some b => some (.let_ a b)
      | _, _ => none
    | .call f es => match passed d (nth ar.funcs f) es with
      | some es => (dropAll (dropC n ar k d) es).map (.call f)
      | none => none
    | .all a b => match dropC n ar k d a, dropC n ar k (d + 1) b with
      | some a, some b => some (.all a b)
      | _, _ => none
    | .exists_ a b => match dropC n ar k d a, dropC n ar k (d + 1) b with
      | some a, some b => some (.exists_ a b)
      | _, _ => none
    | .choose a b => match dropC n ar k d a, dropC n ar k (d + 1) b with
      | some a, some b => some (.choose a b)
      | _, _ => none
    | .collect a b => match dropC n ar k d a, dropC n ar k (d + 1) b with
      | some a, some b => some (.collect a b)
      | _, _ => none
    | .match_ e arms => match dropC n ar k d e, dropAll (dropArm (dropC n ar k) (dropC n ar k) d) arms with
      | some e, some arms => some (.match_ e arms)
      | _, _ => none
    | .store t e => (dropC n ar k d e).map (mkStore t)
    | .enabled a => (dropA n ar k d a).map .enabled
    | .unused => some .unused
def dropA (n : Int) (ar : Arity) : Nat → Nat → Act → Option Act
  | 0, _, _ => none
  | k + 1, d, a => match a with
    | .ret e => (dropC n ar k d e).map .ret
    | .require e a => match dropC n ar k d e, dropA n ar k d a with
      | some e, some a => some (.require e a)
      | _, _ => none
    | .let_ e a => match dropC n ar k d e, dropA n ar k (d + 1) a with
      | some e, some a => some (.let_ e a)
      | _, _ => none
    | .ite e a b => match dropC n ar k d e, dropA n ar k d a, dropA n ar k d b with
      | some e, some a, some b => some (.ite e a b)
      | _, _, _ => none
    | .any e a => match dropC n ar k d e, dropA n ar k (d + 1) a with
      | some e, some a => some (.any e a)
      | _, _ => none
    | .arms as => (dropAll (dropA n ar k d) as).map .arms
    | .call f es => match passed d (nth ar.acts f) es with
      | some es => (dropAll (dropC n ar k d) es).map (.call f)
      | none => none
    | .bind a b => match dropA n ar k d a, dropA n ar k (d + 1) b with
      | some a, some b => some (.bind a b)
      | _, _ => none
    | .match_ part e arms => match dropC n ar k d e, dropAll (dropArm (dropC n ar k) (dropA n ar k) d) arms with
      | some e, some arms => some (.match_ part e arms)
      | _, _ => none
    | .unused => some .unused
end

/-- Every entry of a table below as many locals as it has arguments. A table may go on: what follows is not the source's. -/
def dropTable {α} (f : Nat → α → Option α) : List Nat → List α → Option (List α)
  | [], _ => some []
  | d :: ds, x :: xs => match f d x, dropTable f ds xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none
  | _ :: _, [] => none

def termDepth : Nat := 256

/-- The program for the value `n`. -/
def dropProg (n : Int) (ar : Arity) (l : Prog) : Option Prog :=
  match dropTable (dropC n ar termDepth) ar.funcs l.funcs, dropTable (dropA n ar termDepth) ar.acts l.acts with
  | some fs, some as => some ⟨fs, as, l.defs⟩
  | _, _ => none

/-! ## Lists -/

theorem dropAll_length {α β} {f : α → Option β} : ∀ {xs ys}, dropAll f xs = some ys → ys.length = xs.length
  | [], ys, h => by cases h; rfl
  | x :: xs, ys, h => by
    simp only [dropAll] at h
    split at h <;> cases h
    rename_i e
    simp [dropAll_length e]

theorem dropTable_nth {α} {f : Nat → α → Option α} : ∀ {ds xs ys i d}, dropTable f ds xs = some ys → nth ds i = some d →
    ∃ x y, nth xs i = some x ∧ nth ys i = some y ∧ f d x = some y
  | [], _, _, _, _, _, h => by cases h
  | _ :: _, [], _, _, _, h, _ => by cases h
  | d :: ds, x :: xs, ys, i, d', h, k => by
    simp only [dropTable] at h
    split at h <;> cases h
    rename_i a b
    cases i with
    | zero => cases k; exact ⟨x, _, rfl, rfl, a⟩
    | succ i => exact dropTable_nth (i := i) b k

theorem nth_below {α} {ys : List α} : ∀ {xs : List α} {i}, i < xs.length → nth (xs ++ ys) i = nth xs i
  | [], _, h => by cases h
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => nth_below (xs := xs) (Nat.lt_of_succ_lt_succ h)

theorem nth_last {α} {y : α} : ∀ {xs : List α}, nth (xs ++ [y]) xs.length = some y
  | [] => rfl
  | _ :: xs => nth_last (xs := xs)

theorem frame_more {t : List V} : ∀ {vs env}, frame vs (env ++ t) = frame vs env ++ t
  | [], _ => rfl
  | v :: vs, env => frame_more (vs := vs) (env := v :: env)

theorem frame_length : ∀ {vs env}, (frame vs env).length = env.length + vs.length
  | [], _ => rfl
  | v :: vs, env => by simp only [frame, frame_length (vs := vs), List.length_cons]; omega

theorem evals_length {f : Core → Res V} : ∀ {es vs}, evals f es = .ok vs → vs.length = es.length
  | [], vs, h => by cases h; rfl
  | e :: es, vs, h => by
    simp only [evals] at h
    split at h <;> try contradiction
    split at h <;> cases h
    rename_i k
    simp [evals_length k]

/-! ## Patterns

A pattern looks at the value only, so locals below change nothing, and it binds as many as `binds` says. -/

/-- What `f` does with a pattern, whatever lies below. -/
def Steady (t : List V) (f : Pat → V → List V → Option (List V)) (b : Pat → Option Nat) : Prop :=
  ∀ p m v env, b p = some m → f p v (env ++ t) = (f p v env).map (· ++ t) ∧
    ∀ env', f p v env = some env' → env'.length = env.length + m

theorem fields_steady {t f b} (h : Steady t f b) : ∀ {ps m vs env}, bindsAll b ps = some m →
    fields f ps vs (env ++ t) = (fields f ps vs env).map (· ++ t) ∧
      ∀ env', fields f ps vs env = some env' → env'.length = env.length + m
  | [], m, [], env, k => by cases k; exact ⟨rfl, fun _ e => by cases e; rfl⟩
  | [], _, _ :: _, _, _ => ⟨rfl, fun _ e => by cases e⟩
  | _ :: _, _, [], _, _ => ⟨rfl, fun _ e => by cases e⟩
  | p :: ps, m, v :: vs, env, k => by
    simp only [bindsAll] at k
    split at k <;> cases k
    rename_i a c x y
    obtain ⟨s, l⟩ := h p a v env x
    simp only [fields, s]
    cases e : f p v env with
    | none => exact ⟨rfl, fun _ e => by cases e⟩
    | some env' =>
      obtain ⟨s', l'⟩ := fields_steady h (vs := vs) (env := env') y
      refine ⟨s', fun _ e' => ?_⟩
      rw [l' _ e', l _ e]; omega

theorem same_steady {t f b} (h : Steady t f b) : ∀ {ps m v env}, bindsSame b ps = some m →
    ps.findSome? (fun p => f p v (env ++ t)) = (ps.findSome? fun p => f p v env).map (· ++ t) ∧
      ∀ env', (ps.findSome? fun p => f p v env) = some env' → env'.length = env.length + m
  | [], _, _, _, k => by cases k
  | [p], m, v, env, k => by
    obtain ⟨s, l⟩ := h p m v env k
    simp only [List.findSome?, s]
    cases e : f p v env with
    | none => exact ⟨rfl, fun _ e => by cases e⟩
    | some _ => exact ⟨rfl, fun _ e' => by cases e'; exact l _ e⟩
  | p :: q :: ps, m, v, env, k => by
    simp only [bindsSame] at k
    split at k <;> try contradiction
    rename_i x y
    split at k <;> cases k
    rename_i same
    cases Nat.eq_of_beq_eq_true same
    obtain ⟨s, l⟩ := h p _ v env x
    have rest := same_steady h (ps := q :: ps) (v := v) (env := env) y
    generalize q :: ps = tl at rest ⊢
    simp only [List.findSome?_cons, s]
    cases e : f p v env with
    | none => exact rest
    | some _ => exact ⟨rfl, fun _ e' => by cases e'; exact l _ e⟩

/-- With less depth a pattern that has a count needs no more. -/
theorem matches_steady {t} : ∀ k, Steady t (matches_ k) (binds k)
  | 0 => fun _ _ _ _ h => by cases h
  | k + 1 => fun p m v env h => by
    cases p with
    | wild => cases h; exact ⟨rfl, fun _ e => by cases e; rfl⟩
    | bind => cases h; exact ⟨rfl, fun _ e => by cases e; rfl⟩
    | lit w =>
      cases h
      simp only [matches_]
      split
      · exact ⟨rfl, fun _ e => by cases e; rfl⟩
      · exact ⟨rfl, fun _ e => by cases e⟩
    | con i ps =>
      simp only [matches_]
      cases v with
      | con j vs =>
        simp only
        split
        · exact fields_steady (matches_steady k) h
        · exact ⟨rfl, fun _ e => by cases e⟩
      | _ => exact ⟨rfl, fun _ e => by cases e⟩
    | or ps => exact same_steady (matches_steady k) h

/-! ## Folding changes no result -/

theorem literals_more {p k env} : ∀ {es vs}, literals es = some vs → More (evals (eval p k env) es) (.ok vs)
  | [], vs, h => by cases h; exact .inr rfl
  | e :: es, vs, h => by
    cases e <;> simp only [literals] at h <;> try contradiction
    rename_i v
    cases r : literals es with
    | none => rw [r] at h; cases h
    | some us =>
      rw [r] at h
      cases h
      cases k with
      | zero => exact .inl ⟨_, rfl⟩
      | succ k =>
        rw [Sym.evals_cons]
        change More ((evals (eval p (k + 1) env) es).bind _) _
        rcases literals_more (p := p) (k := k + 1) (env := env) r with ⟨g, e⟩ | e
        · rw [e]; exact .inl ⟨g, rfl⟩
        · rw [e]; exact .inr rfl

theorem More.trans {α} {a b c : Res α} (h : More a b) (k : More b c) : More a c := by
  rcases h with h | rfl
  · exact .inl h
  · exact k

theorem op_folds {p k env o es} : More (eval p (k + 1) env (.op o es)) (eval p (k + 1) env (mkOp o es)) := by
  unfold mkOp
  split
  · rename_i vs l
    split
    · exact .inr rfl
    split
    · rename_i v a
      change More ((evals (eval p k env) es).bind (apply o)) (.ok v)
      rcases literals_more (p := p) (k := k) (env := env) l with ⟨g, e⟩ | e
      · rw [e]; exact .inl ⟨g, rfl⟩
      · rw [e]; exact .inr a
    · exact .inr rfl
  · exact .inr rfl

theorem con_folds {p k env i es} : More (eval p (k + 1) env (.con i es)) (eval p (k + 1) env (mkCon i es)) := by
  unfold mkCon
  split
  · rename_i vs l
    change More ((evals (eval p k env) es).bind _) (.ok (V.con i vs))
    rcases literals_more (p := p) (k := k) (env := env) l with ⟨g, e⟩ | e
    · rw [e]; exact .inl ⟨g, rfl⟩
    · rw [e]; exact .inr rfl
  · exact .inr rfl

theorem list_folds {p k env es} : More (eval p (k + 1) env (.list es)) (eval p (k + 1) env (mkList es)) := by
  unfold mkList
  split
  · rename_i vs l
    change More ((evals (eval p k env) es).bind _) (.ok (V.list vs))
    rcases literals_more (p := p) (k := k) (env := env) l with ⟨g, e⟩ | e
    · rw [e]; exact .inl ⟨g, rfl⟩
    · rw [e]; exact .inr rfl
  · exact .inr rfl

theorem store_folds {p k env t e} : More (eval p (k + 1) env (.store t e)) (eval p (k + 1) env (mkStore t e)) := by
  unfold mkStore
  split
  · rename_i z
    split
    · exact .inr rfl
    · rename_i pos
      cases k with
      | zero => exact .inl ⟨_, rfl⟩
      | succ k =>
        change More ((natural p.defs typeDepth .nat (.int z)).bind _) _
        have : natural p.defs typeDepth .nat (.int z) = .ok true := by
          rw [show typeDepth = 12031 + 1 from rfl]
          simp only [natural, pos]
          rfl
        rw [this]
        exact .inr rfl
  · exact .inr rfl

theorem folding_more {p k env es raw folded} {r : Res V} (a : More r (eval p k env raw))
    (b : More (eval p k env raw) (eval p k env folded)) : More r (eval p k env (folding es raw folded)) := by
  unfold folding
  split
  · exact a
  · exact More.trans a b

/-! ## The two programs do the same -/

/-- `p` is the program that `l` becomes for `n`. `l` may have more functions than the source. -/
structure Drops (n : Int) (ar : Arity) (l p : Prog) : Prop where
  funcs : ∀ i d, nth ar.funcs i = some d → ∃ b b' k, nth l.funcs i = some b ∧ nth p.funcs i = some b' ∧
    dropC n ar k d b = some b'
  acts : ∀ i d, nth ar.acts i = some d → ∃ b b' k, nth l.acts i = some b ∧ nth p.acts i = some b' ∧
    dropA n ar k d b = some b'
  /-- The two may have other bounds in their types, which no value that is stored depends on. -/
  defs : ∀ k t v, natural l.defs k t v = natural p.defs k t v

/-- Whether a natural number is negative does not depend on a declaration. -/
theorem natural_defs {ds es : Defs} : ∀ k t v, natural ds k t v = natural es k t v
  | 0, _, _ => rfl
  | k + 1, t, v => by
    have ih : ∀ t, natural ds k t = natural es k t := fun t => funext (natural_defs k t)
    cases t <;> cases v <;> simp only [natural, ih]

theorem Drops.with_defs {n ar l p} (h : Drops n ar l p) (ds : Defs) : Drops n ar l { p with defs := ds } :=
  ⟨h.funcs, h.acts, fun k t v => natural_defs k t v⟩

theorem dropProg_drops {n ar l p} (h : dropProg n ar l = some p) : Drops n ar l p := by
  unfold dropProg at h
  split at h <;> cases h
  rename_i a b
  exact ⟨fun i d e => let ⟨x, y, p, q, r⟩ := dropTable_nth a e; ⟨x, y, _, p, q, r⟩,
    fun i d e => let ⟨x, y, p, q, r⟩ := dropTable_nth b e; ⟨x, y, _, p, q, r⟩, fun _ _ _ => rfl⟩

theorem evals_both {f g : Core → Res V} {r : Core → Option Core} (h : ∀ e e', r e = some e' → More (f e) (g e')) :
    ∀ {es es'}, dropAll r es = some es' → More (evals f es) (evals g es')
  | [], es', k => by cases k; exact .inr rfl
  | e :: es, es', k => by
    simp only [dropAll] at k
    split at k <;> cases k
    rename_i a b
    rw [Sym.evals_cons, Sym.evals_cons]
    exact (h _ _ a).bind fun _ => (evals_both h b).bind fun _ => .rfl'

theorem runs_both {α β} {f : α → Run} {g : β → Run} {r : α → Option β} (h : ∀ a b, r a = some b → MoreRun (f a) (g b)) :
    ∀ {as bs}, dropAll r as = some bs → MoreRun (runs f as) (runs g bs)
  | [], bs, k => by cases k; exact .inr rfl
  | a :: as, bs, k => by
    simp only [dropAll] at k
    split at k <;> cases k
    rename_i x y
    exact Sym.join_more (h _ _ x) (runs_both h y)

/-- The arm that is taken, on both sides, with the locals that it binds. -/
def Arms {β γ} (n : Int) (b : Nat → β → Option γ) : Option (List V × β) → Option (List V × γ) → Prop
  | none, none => True
  | some (e, x), some (e', y) => e = e' ++ [.int n] ∧ b e'.length x = some y
  | _, _ => False

/-- One side is a gap, or both choose alike. -/
def Chosen {β γ} (n : Int) (b : Nat → β → Option γ) (r : Res (Option (List V × β))) (s : Res (Option (List V × γ))) : Prop :=
  (∃ g, r = .gap g) ∨ (r = .fault ∧ s = .fault) ∨ ∃ x y, r = .ok x ∧ s = .ok y ∧ Arms n b x y

theorem select_both {β γ} {f g : List V → Core → Res V} {n} {r : Nat → Core → Option Core} {b : Nat → β → Option γ}
    (h : ∀ env e e', r env.length e = some e' → More (f (env ++ [.int n]) e) (g env e')) {v env} :
    ∀ {as as'}, dropAll (dropArm r b env.length) as = some as' →
      Chosen n b (select f v (env ++ [.int n]) as) (select g v env as')
  | [], as', k => by cases k; exact .inr (.inr ⟨none, none, rfl, rfl, trivial⟩)
  | (p, c, x) :: as, as', k => by
    simp only [dropAll] at k
    split at k <;> cases k
    rename_i arm rest
    have later := select_both h (v := v) rest
    simp only [dropArm] at arm
    split at arm <;> try contradiction
    rename_i m count
    obtain ⟨same, len⟩ := matches_steady (t := [.int n]) patDepth p m v env count
    split at arm <;> try contradiction
    rename_i y body
    cases c with
    | none =>
      cases arm
      simp only [select, same]
      cases e : matches_ patDepth p v env with
      | none => exact later
      | some env' => exact .inr (.inr ⟨_, _, rfl, rfl, rfl, by rw [len _ e]; exact body⟩)
    | some c =>
      simp only at arm
      split at arm <;> cases arm
      rename_i c' guard
      simp only [select, same]
      cases e : matches_ patDepth p v env with
      | none => exact later
      | some env' =>
        rw [← len _ e] at guard body
        simp only [Option.map_some]
        rcases h env' c c' guard with ⟨g, e'⟩ | e'
        · rw [e']; exact .inl ⟨g, rfl⟩
        · rw [← e']
          split
          · exact .inr (.inr ⟨_, _, rfl, rfl, rfl, body⟩)
          · exact later
          · exact .inl ⟨_, rfl⟩
          · exact .inr (.inl ⟨rfl, rfl⟩)
          · exact .inl ⟨_, rfl⟩

theorem passed_some {d want es rest} (h : passed d want es = some rest) :
    es = .var d :: rest ∧ want = some rest.length := by
  unfold passed at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> cases h
  rename_i ok
  simp only [Bool.and_eq_true] at ok
  rw [Nat.eq_of_beq_eq_true ok.1, Nat.eq_of_beq_eq_true ok.2]
  exact ⟨rfl, rfl⟩

/-- The number, wherever it is asked for. -/
theorem number_at {p : Prog} {k env n} : More (eval p k (env ++ [.int n]) (.var env.length)) (.ok (.int n)) := by
  cases k with
  | zero => exact .inl ⟨_, rfl⟩
  | succ k =>
    refine .inr ?_
    change evLocal _ _ = _
    simp only [evLocal, nth_last]

/-- The arguments of a call: the number and then those of the source. -/
theorem args_both {l p : Prog} {k env n} {r : Core → Option Core} {es es'}
    (h : ∀ e e', r e = some e' → More (eval l k (env ++ [.int n]) e) (eval p k env e')) (d : dropAll r es = some es') :
    More (evals (eval l k (env ++ [.int n])) (.var env.length :: es))
      ((evals (eval p k env) es').bind fun vs => .ok (.int n :: vs)) := by
  rw [Sym.evals_cons]
  rcases number_at (p := l) (k := k) (env := env) (n := n) with ⟨g, e⟩ | e
  · rw [e]; exact .inl ⟨g, rfl⟩
  · rw [e]; exact (evals_both h d).bind fun _ => .rfl'

theorem frame_number {n : Int} {vs : List V} : frame (.int n :: vs) [] = frame vs [] ++ [.int n] :=
  frame_more (t := [.int n]) (vs := vs) (env := [])

theorem frame_nil {vs : List V} : (frame vs []).length = vs.length := by simp [frame_length]

section
variable {n : Int} {ar : Arity} {l p : Prog}

/-- At one fuel, for terms at any depth of the walk. -/
def SimC (n : Int) (ar : Arity) (l p : Prog) (m : Nat) : Prop := ∀ k env e e', dropC n ar k env.length e = some e' →
  More (eval l m (env ++ [.int n]) e) (eval p m env e')
def SimA (n : Int) (ar : Arity) (l p : Prog) (m : Nat) : Prop := ∀ k env a a', dropA n ar k env.length a = some a' →
  MoreRun (run l m (env ++ [.int n]) a) (run p m env a')

theorem simC_step (h : Drops n ar l p) {m} (ev : SimC n ar l p m) (rn : SimA n ar l p m) : SimC n ar l p (m + 1) := by
  intro k env e e' d
  cases k with
  | zero => cases d
  | succ k =>
  have under : ∀ {b b'} (v : V), dropC n ar k (env.length + 1) b = some b' →
      More (eval l m (v :: (env ++ [.int n])) b) (eval p m (v :: env) b') := fun v x => ev k (v :: env) _ _ x
  cases e with
  | lit v => cases d; exact .rfl'
  | var i =>
    simp only [dropC] at d
    split at d
    · rename_i lt
      cases d
      refine .inr ?_
      change evLocal _ _ = evLocal _ _
      simp only [evLocal, nth_below (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true lt))]
    · split at d <;> cases d
      rename_i eq
      cases Nat.eq_of_beq_eq_true eq
      exact number_at
  | op o es =>
    simp only [dropC, Option.map_eq_some_iff] at d
    obtain ⟨fs, d, rfl⟩ := d
    exact folding_more (((evals_both (ev k env) d)).bind fun _ => .rfl') op_folds
  | con i es =>
    simp only [dropC, Option.map_eq_some_iff] at d
    obtain ⟨fs, d, rfl⟩ := d
    exact folding_more (((evals_both (ev k env) d)).bind fun _ => .rfl') con_folds
  | list es =>
    simp only [dropC, Option.map_eq_some_iff] at d
    obtain ⟨fs, d, rfl⟩ := d
    exact folding_more (((evals_both (ev k env) d)).bind fun _ => .rfl') list_folds
  | ite a b c =>
    simp only [dropC] at d
    split at d <;> cases d
    rename_i x y z
    exact Sym.onBool_more (yes := fun _ => _) (no := fun _ => _) (yes' := fun _ => _) (no' := fun _ => _)
      (ev _ _ _ _ x) (ev _ _ _ _ y) (ev _ _ _ _ z)
  | let_ a b =>
    simp only [dropC] at d
    split at d <;> cases d
    rename_i x y
    exact (ev _ _ _ _ x).bind fun v => under v y
  | call f es =>
    simp only [dropC] at d
    split at d <;> try contradiction
    rename_i rest q
    obtain ⟨rfl, want⟩ := passed_some q
    simp only [Option.map_eq_some_iff] at d
    obtain ⟨fs, d, rfl⟩ := d
    obtain ⟨b, b', j, at_, at', body⟩ := h.funcs f _ want
    change More (evCall l (eval l m) _ f _) (evCall p (eval p m) env f fs)
    unfold evCall
    rcases args_both (ev k env) d with ⟨g, e⟩ | e
    · rw [e]; exact .inl ⟨g, rfl⟩
    · rw [e]
      cases r : evals (eval p m env) fs with
      | gap g => exact .inl ⟨g, rfl⟩
      | fault => exact .rfl'
      | ok vs =>
        simp only [Res.bind, at_, at', frame_number]
        refine ev j _ _ _ ?_
        rw [frame_nil, evals_length r, dropAll_length d]
        exact body
  | all a b =>
    simp only [dropC] at d
    split at d <;> cases d
    rename_i x y
    exact (Sym.elements_more (ev _ _ _ _ x)).bind fun _ => Sym.quant_more fun v => under v y
  | exists_ a b =>
    simp only [dropC] at d
    split at d <;> cases d
    rename_i x y
    exact (Sym.elements_more (ev _ _ _ _ x)).bind fun _ => Sym.quant_more fun v => under v y
  | choose a b =>
    simp only [dropC] at d
    split at d <;> cases d
    rename_i x y
    exact (Sym.elements_more (ev _ _ _ _ x)).bind fun _ => Sym.first_more fun v => under v y
  | collect a b =>
    simp only [dropC] at d
    split at d <;> cases d
    rename_i x y
    exact (Sym.elements_more (ev _ _ _ _ x)).bind fun _ => (Sym.gather_more fun v => under v y).bind fun _ => .rfl'
  | match_ e arms =>
    simp only [dropC] at d
    split at d <;> cases d
    rename_i x y
    refine (ev _ _ _ _ x).bind fun v => ?_
    change More ((select (eval l m) _ _ _).bind _) ((select (eval p m) _ _ _).bind _)
    rcases select_both (v := v) (fun env e e' => ev k env e e') y with ⟨g, e⟩ | ⟨a, b⟩ | ⟨s, t, a, b, c⟩
    · rw [e]; exact .inl ⟨g, rfl⟩
    · rw [a, b]; exact .rfl'
    · rw [a, b]
      cases s with
      | none => cases t with
        | none => exact .rfl'
        | some => cases c
      | some s => cases t with
        | none => cases c
        | some t =>
          obtain ⟨_, _⟩ := s
          obtain ⟨rfl, c⟩ := c
          exact ev _ _ _ _ c
  | store t e =>
    simp only [dropC, Option.map_eq_some_iff] at d
    obtain ⟨e', d, rfl⟩ := d
    refine More.trans ((ev _ _ _ _ d).bind fun v => ?_) store_folds
    rw [h.defs]
    exact .rfl'
  | enabled a =>
    simp only [dropC, Option.map_eq_some_iff] at d
    obtain ⟨a', d, rfl⟩ := d
    change More (evEnabled (run l m _ a)) (evEnabled (run p m env a'))
    rcases rn k env a a' d with ⟨g, e⟩ | e
    · rw [e]; exact .inl ⟨g, rfl⟩
    · rw [← e]; exact .rfl'
  | unused => cases d; exact .rfl'

theorem simA_step (h : Drops n ar l p) {m} (ev : SimC n ar l p m) (rn : SimA n ar l p m) : SimA n ar l p (m + 1) := by
  intro k env a a' d
  cases k with
  | zero => cases d
  | succ k =>
  have under : ∀ {b b'} (v : V), dropA n ar k (env.length + 1) b = some b' →
      MoreRun (run l m (v :: (env ++ [.int n])) b) (run p m (v :: env) b') := fun v x => rn k (v :: env) _ _ x
  cases a with
  | ret e =>
    simp only [dropA, Option.map_eq_some_iff] at d
    obtain ⟨e', d, rfl⟩ := d
    exact Sym.after_more (ev _ _ _ _ d) fun _ => .rfl'
  | require e a =>
    simp only [dropA] at d
    split at d <;> cases d
    rename_i x y
    exact Sym.onBool_moreRun (yes := fun _ => _) (no := fun _ => _) (yes' := fun _ => _) (no' := fun _ => _)
      (ev _ _ _ _ x) (rn _ _ _ _ y) .rfl'
  | let_ e a =>
    simp only [dropA] at d
    split at d <;> cases d
    rename_i x y
    exact Sym.after_more (ev _ _ _ _ x) fun v => under v y
  | ite e a b =>
    simp only [dropA] at d
    split at d <;> cases d
    rename_i x y z
    exact Sym.onBool_moreRun (yes := fun _ => _) (no := fun _ => _) (yes' := fun _ => _) (no' := fun _ => _)
      (ev _ _ _ _ x) (rn _ _ _ _ y) (rn _ _ _ _ z)
  | any e a =>
    simp only [dropA] at d
    split at d <;> cases d
    rename_i x y
    exact Sym.after_more (Sym.elements_more (ev _ _ _ _ x)) fun _ => Sym.runs_more fun v => under v y
  | arms as =>
    simp only [dropA, Option.map_eq_some_iff] at d
    obtain ⟨as', d, rfl⟩ := d
    exact runs_both (rn k env) d
  | call f es =>
    simp only [dropA] at d
    split at d <;> try contradiction
    rename_i rest q
    obtain ⟨rfl, want⟩ := passed_some q
    simp only [Option.map_eq_some_iff] at d
    obtain ⟨fs, d, rfl⟩ := d
    obtain ⟨b, b', j, at_, at', body⟩ := h.acts f _ want
    change MoreRun (rnCall l (interp l m) _ f _) (rnCall p (interp p m) env f fs)
    unfold rnCall
    rcases args_both (ev k env) d with ⟨g, e⟩ | e
    · rw [show evals ((interp l m).ev _) _ = _ from e]; exact .inl ⟨g, rfl⟩
    · rw [show evals ((interp l m).ev _) _ = _ from e]
      change MoreRun _ (Run.after (evals (eval p m env) fs) _)
      cases r : evals (eval p m env) fs with
      | gap g => exact .inl ⟨g, rfl⟩
      | fault => exact .rfl'
      | ok vs =>
        simp only [Res.bind, Run.after, at_, at', frame_number]
        refine rn j _ _ _ ?_
        rw [frame_nil, evals_length r, dropAll_length d]
        exact body
  | bind a b =>
    simp only [dropA] at d
    split at d <;> cases d
    rename_i x y
    change MoreRun (rnBind (run l m) _ b (run l m _ a)) (rnBind (run p m) env _ (run p m env _))
    rcases rn _ _ _ _ x with ⟨g, e⟩ | e
    · rw [e]; exact .inl ⟨g, rfl⟩
    · rw [← e]
      cases run l m (env ++ [.int n]) a with
      | gap => exact .rfl'
      | done => exact Sym.join_more .rfl' (Sym.runs_more fun v => under v y)
  | match_ part e arms =>
    simp only [dropA] at d
    split at d <;> cases d
    rename_i x y
    refine Sym.after_more (ev _ _ _ _ x) fun v => ?_
    rcases select_both (v := v) (fun env e e' => ev k env e e') y with ⟨g, e⟩ | ⟨a, b⟩ | ⟨s, t, a, b, c⟩
    · change MoreRun (Run.after (select (eval l m) _ _ _) _) _; rw [e]; exact .inl ⟨g, rfl⟩
    · change MoreRun (Run.after (select (eval l m) _ _ _) _) (Run.after (select (eval p m) _ _ _) _)
      rw [a, b]; exact .rfl'
    · change MoreRun (Run.after (select (eval l m) _ _ _) _) (Run.after (select (eval p m) _ _ _) _)
      rw [a, b]
      cases s with
      | none => cases t with
        | none => exact .rfl'
        | some => cases c
      | some s => cases t with
        | none => cases c
        | some t =>
          obtain ⟨_, _⟩ := s
          obtain ⟨rfl, c⟩ := c
          exact rn _ _ _ _ c
  | unused => cases d; exact .rfl'

/-- Where the lifted program has a result for `n`, the program for `n` has the same. -/
theorem sim (h : Drops n ar l p) : ∀ m, SimC n ar l p m ∧ SimA n ar l p m
  | 0 => ⟨fun _ _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ _ => .inl ⟨_, rfl⟩⟩
  | m + 1 => let ⟨ev, rn⟩ := sim h m; ⟨simC_step h ev rn, simA_step h ev rn⟩

/-- A call of a function with values, as the loader and the search make it. -/
theorem call_drops (h : Drops n ar l p) {f m r} {vs : List V} (arity : nth ar.funcs f = some vs.length)
    (e : eval l (m + 2) [] (.call f (.lit (.int n) :: vs.map .lit)) = r) (some : ∀ g, r ≠ .gap g) :
    eval p (m + 2) [] (.call f (vs.map .lit)) = r := by
  obtain ⟨b, b', j, at_, at', body⟩ := h.funcs f _ arity
  have lits : ∀ (q : Prog) (us : List V), evals (eval q (m + 1) []) (us.map .lit) = .ok us := by
    intro q us
    induction us with
    | nil => rfl
    | cons u us ih => simp only [List.map_cons, Sym.evals_cons, ih]; rfl
  change evCall l (eval l (m + 1)) [] f ((.int n :: vs).map .lit) = r at e
  change evCall p (eval p (m + 1)) [] f _ = r
  unfold evCall at e ⊢
  rw [lits] at e ⊢
  simp only [Res.bind, at_, at', frame_number] at e ⊢
  rcases (sim h (m + 1)).1 j (frame vs []) b b' (by rw [frame_nil]; exact body) with ⟨g, gap⟩ | same
  · exact absurd (e.symm.trans gap) (some g)
  · exact same.symm.trans e

theorem run_drops (h : Drops n ar l p) {i m ws f} {vs : List V} (arity : nth ar.acts i = some vs.length)
    (e : run l (m + 2) [] (.call i (.lit (.int n) :: vs.map .lit)) = .done ws f) :
    run p (m + 2) [] (.call i (vs.map .lit)) = .done ws f := by
  obtain ⟨b, b', j, at_, at', body⟩ := h.acts i _ arity
  have lits : ∀ (q : Prog) (us : List V), evals ((interp q (m + 1)).ev []) (us.map .lit) = .ok us := by
    intro q us
    induction us with
    | nil => rfl
    | cons u us ih => simp only [List.map_cons, Sym.evals_cons, ih]; rfl
  change rnCall l (interp l (m + 1)) [] i ((.int n :: vs).map .lit) = _ at e
  change rnCall p (interp p (m + 1)) [] i _ = _
  unfold rnCall at e ⊢
  rw [lits] at e ⊢
  simp only [Run.after, at_, at', frame_number] at e ⊢
  rcases (sim h (m + 1)).2 j (frame vs []) b b' (by rw [frame_nil]; exact body) with ⟨g, gap⟩ | same
  · cases e.symm.trans gap
  · exact same.symm.trans e

end

end F0.V11.Number
