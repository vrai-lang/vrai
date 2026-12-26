import NumberLift

/-!
# Types with the number as a bound

A state type such as `0..=N` is another type for each number, so no list of definitions is the one of the lifted program. `Fits` is such
a type with the number left open. `Fits.core` writes the range check of that type as an expression, which the lifted program has
as one more function. So the checkers follow it as they follow an invariant of the source, and it is asked at the same place.

`Fits.like` says that a type of the source is this one for the number, and `fits_within` that the expression then gives what the
range check gives.
-/

namespace F0.V11.Number
open SourceSem (Res Gap)
open F0.V11.Sym (More)

/-- A bound of a range: the number, or an integer that is the same for every number. -/
inductive Bound where
  | num
  | const (z : Int)
  deriving DecidableEq, Repr

def Bound.at (n : Int) : Bound → Int
  | .num => n
  | .const z => z

/-- With the number in local `p`. -/
def Bound.core (p : Nat) : Bound → Core
  | .num => .var p
  | .const z => .lit (.int z)

inductive Fits where
  /-- Nothing is asked. -/
  | free
  | range (a b : Bound) (inclusive : Bool)
  /-- The constructors, each with its place and what is asked of its payload. -/
  | con (arms : List (Nat × List Fits))
  /-- Of each element. -/
  | list (t : Fits)

/-- The constructors of a type. -/
def armsOf (defs : Defs) : Ty → List (Nat × List Ty)
  | .data d => match nth defs d with
    | some cs => cs.zipIdx.map fun (ts, i) => (i, ts)
    | none => []
  | .opt t => [(0, []), (1, [t])]
  | .res t e => [(0, [t]), (1, [e])]
  | .tuple ts => [(0, ts)]
  | _ => []

def elemOf : Ty → Option Ty
  | .set t | .seq t => some t
  | .map k v => some (.tuple [k, v])
  | _ => none

/-- Two lists have the same length, and their elements are related one by one. -/
def Paired {α β} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Paired R as bs
  | _, _ => False

/-- The source reader stores inclusive endpoints even for a half-open range. -/
def Bound.upper (b : Bound) (inclusive : Bool) (n : Int) : Int :=
  if inclusive then b.at n else b.at n - 1

/-- The type `t` is this one for the number `n`. The first argument bounds the depth. -/
def Fits.like (n : Int) (defs : Defs) : Nat → Fits → Ty → Prop
  | 0, _, _ => False
  | k + 1, f, t => match f with
    | .free => t = .never
    | .range a b inc => t = .range (a.at n) (b.upper inc n)
    | .con arms => Paired (fun (i, fs) (j, ts) => i = j ∧ Paired (like n defs k) fs ts) arms (armsOf defs t)
    | .list f => match elemOf t with
      | some t => like n defs k f t
      | none => False

/-- An expression that has no value. -/
def stuck : Core := .op .not [.lit (.int 0)]

def compareBound (inc : Bool) (a b : Core) : Core := .op (.rel (if inc then .le else .lt)) [a, b]

/-- The fields of a payload, which the last locals are. -/
def payload (f : Fits → Core) : List Fits → Core
  | [] => .lit (.bool true)
  | t :: ts => .ite (.let_ (.var ts.length) (f t)) (payload f ts) (.lit (.bool false))

/-- Whether local 0 has the type, with the number in local `p`. -/
def Fits.core : Nat → Nat → Fits → Core
  | 0, _, _ => stuck
  | k + 1, p, f => match f with
    | .free => .lit (.bool true)
    | .range a b inc =>
      .ite (compareBound true (a.core p) (.var 0)) (compareBound inc (.var 0) (b.core p)) (.lit (.bool false))
    | .con arms => .match_ (.var 0) (arms.map (fun (i, fs) =>
        (.con i (fs.map fun _ => .bind), none, payload (core k (p + fs.length + 1)) fs)) ++ [(.wild, none, stuck)])
    | .list f => .all (.var 0) (core k (p + 1) f)

/-- The second answer, if the first is yes. -/
def next (x r : Res Bool) : Res Bool := match x with
  | .ok true => r
  | s => s

def truth (r : Res Bool) : Res V := r.bind fun b => .ok (.bool b)

section
variable {q : Prog} {n : Int} {defs : Defs}

theorem local_more {m env p v} (h : nth env p = some v) : More (eval q m env (.var p)) (.ok v) := by
  cases m with
  | zero => exact .inl ⟨_, rfl⟩
  | succ m => refine .inr ?_; change evLocal _ _ = _; simp only [evLocal, h]

theorem lit_more {m env v} : More (eval q m env (.lit v)) (.ok v) := by
  cases m with
  | zero => exact .inl ⟨_, rfl⟩
  | succ m => exact .rfl'

theorem bound_more {m env p} (b : Bound) (h : nth env p = some (.int n)) : More (eval q m env (b.core p)) (.ok (.int (b.at n))) := by
  cases b with
  | num => exact local_more h
  | const z => exact lit_more

theorem stuck_more {m env r} : More (eval q m env stuck) r := by
  rcases m with _ | _ | m <;> exact .inl ⟨_, rfl⟩

theorem rel_more (op : Rel) {m env a b x y} (h : More (eval q m env a) (.ok x)) (k : More (eval q m env b) (.ok y)) :
    More (eval q (m + 1) env (.op (.rel op) [a, b])) (apply (.rel op) [x, y]) := by
  change More ((evals (eval q m env) [a, b]).bind (apply (.rel op))) ((Res.ok [x, y]).bind (apply (.rel op)))
  refine More.bind ?_ fun _ => .rfl'
  rw [Sym.evals_cons, Sym.evals_cons]
  rcases h with ⟨g, e⟩ | e
  · rw [e]; exact .inl ⟨g, rfl⟩
  · rw [e]
    rcases k with ⟨g, e⟩ | e
    · rw [e]; exact .inl ⟨g, rfl⟩
    · rw [e]; exact .rfl'

/-- What the expression of one type is worth. -/
def Good (q : Prog) (n : Int) (defs : Defs) (k : Nat) (f : Fits) (t : Ty) : Prop := ∀ m p env x, nth env p = some (.int n) →
  nth env 0 = some x → More (eval q m env (f.core k p)) (truth (within defs k t x))

theorem binds_all {k env} : ∀ {fs : List Fits} {vs : List V}, fs.length = vs.length →
    fields (matches_ (k + 1)) (fs.map fun _ => .bind) vs env = some (frame vs env)
  | [], [], _ => rfl
  | _ :: fs, v :: vs, h => by
    simp only [List.map_cons, fields, matches_, frame]
    exact binds_all (Nat.succ.inj h)

theorem binds_none {k env} : ∀ {fs : List Fits} {vs : List V}, fs.length ≠ vs.length →
    fields (matches_ (k + 1)) (fs.map fun _ => .bind) vs env = none
  | [], [], h => absurd rfl h
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: fs, v :: vs, h => by
    simp only [List.map_cons, fields, matches_]
    exact binds_none fun e => h (congrArg Nat.succ e)

theorem pat_con {i j ps vs env} : matches_ patDepth (.con i ps) (.con j vs) env =
    if Nat.beq i j then fields (matches_ (12030 + 1)) ps vs env else none := by
  rw [show patDepth = 12030 + 1 + 1 from rfl]
  rfl

theorem nth_frame {v : V} {env} : ∀ {vs}, nth (frame vs (v :: env)) vs.length = some v := by
  intro vs
  have := frame_more (t := v :: env) (vs := vs) (env := [])
  rw [List.nil_append] at this
  have len : (frame vs []).length = vs.length := frame_nil
  rw [this, ← len]
  generalize frame vs [] = xs
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem nth_under {env} {i : Nat} : ∀ {vs : List V}, nth (frame vs env) (i + vs.length) = nth env i
  | [] => rfl
  | v :: vs => by
    rw [show i + (v :: vs).length = (i + 1) + vs.length by simp only [List.length_cons]; omega]
    exact nth_under (vs := vs) (env := v :: env)

theorem ite_gap {m env a b c g} (h : eval q m env a = .gap g) : eval q (m + 1) env (.ite a b c) = .gap g := by
  change onBool (eval q m env a) (fun _ => eval q m env b) (fun _ => eval q m env c) .fault .gap = _
  rw [h]; rfl

theorem ite_more {m env a b x} {r : Res Bool} (h : More (eval q m env a) (truth x)) (k : More (eval q m env b) (truth r)) :
    More (eval q (m + 1) env (.ite a b (.lit (.bool false)))) (truth (next x r)) := by
  change More (onBool (eval q m env a) (fun _ => eval q m env b) (fun _ => eval q m env (.lit (.bool false))) .fault .gap) _
  rcases h with ⟨g, e⟩ | e
  · rw [e]; exact .inl ⟨g, rfl⟩
  · rw [e]
    cases x with
    | ok b => cases b with
      | true => exact k
      | false => exact lit_more
    | fault => exact .rfl'
    | gap g => exact .rfl'

theorem payload_more {k m P env'} (at_ : nth env' P = some (.int n)) : ∀ {fs ts vs env}, Paired (fun f t => Good q n defs k f t) fs ts →
    fs.length = vs.length → env' = frame vs env → More (eval q m env' (payload (Fits.core k (P + 1)) fs))
      (truth (allOk (fun (t, v) => within defs k t v) (ts.zip vs)))
  | [], [], [], _, _, _, _ => lit_more
  | f :: fs, t :: ts, v :: vs, env, good, len, e => by
    cases m with
    | zero => exact .inl ⟨_, rfl⟩
    | succ m =>
      have size : fs.length = vs.length := Nat.succ.inj len
      have rest := payload_more (m := m) at_ (vs := vs) (env := v :: env) good.2 size e
      have here : More (eval q m env' (.let_ (.var fs.length) (Fits.core k (P + 1) f))) (truth (within defs k t v)) := by
        cases m with
        | zero => exact .inl ⟨_, rfl⟩
        | succ m =>
          have var : nth env' fs.length = some v := by rw [e, size]; exact nth_frame
          exact More.trans ((local_more (q := q) (m := m) var).bind (k' := fun v' => eval q m (v' :: env') _) fun _ => .rfl')
            (good.1 m (P + 1) (v :: env') v at_ rfl)
      exact ite_more here rest
  | [], _ :: _, _, _, h, _, _ => h.elim
  | _ :: _, [], _, _, h, _, _ => h.elim
  | [], [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, _, [], _, _, h, _ => by cases h

theorem arm_within {k t i ts} {vs : List V} (m : (i, ts) ∈ armsOf defs t) (len : ts.length = vs.length) :
    within defs (k + 1) t (.con i vs) = allOk (fun (t, v) => within defs k t v) (ts.zip vs) := by
  have beq : Nat.beq ts.length vs.length = true := by rw [len]; exact Nat.beq_refl _
  cases t <;> simp only [armsOf, List.not_mem_nil] at m
  case data d =>
    split at m
    · rename_i cs e
      simp only [List.mem_map, Prod.mk.injEq, Prod.exists] at m
      obtain ⟨ts', j, m, rfl, rfl⟩ := m
      have at_ : nth cs j = some ts' := by
        rw [Sym.nth_get]; exact List.mem_zipIdx_iff_getElem?.mp m
      simp only [within, e, Option.bind, at_, beq, ite_true]
    · cases m
  case opt t =>
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases vs with
      | nil => rfl
      | cons => cases len
    · match vs, len with
      | [v], _ => rfl
  case res t e =>
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    rcases m with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · match vs, len with
      | [v], _ => rfl
  case tuple us =>
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at m
    obtain ⟨rfl, rfl⟩ := m
    simp only [within, beq, ite_true]

theorem quant_all {f : V → Res Bool} : ∀ {vs}, quant true (fun v => truth (f v)) vs = truth (allOk f vs)
  | [] => rfl
  | v :: vs => by
    simp only [quant, allOk]
    cases e : f v with
    | ok b => cases b with
      | true => exact quant_all
      | false => rfl
    | _ => rfl

theorem Paired.imp {α β} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) : ∀ {as bs}, Paired R as bs → Paired S as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, k => ⟨h _ _ k.1, k.2.imp h⟩
  | [], _ :: _, k => k.elim
  | _ :: _, [], k => k.elim

theorem Paired.same_length {α β} {R : α → β → Prop} : ∀ {as : List α} {bs : List β}, Paired R as bs → as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, k => congrArg Nat.succ k.2.same_length
  | [], _ :: _, k => k.elim
  | _ :: _, [], k => k.elim

/-- The expression of a type has the value of the range check, or none. -/
theorem fits_core : ∀ k f t, f.like n defs k t → Good q n defs k f t
  | 0, _, _, h => h.elim
  | k + 1, f, t, h => by
    intro m p env x num here
    cases m with
    | zero => exact .inl ⟨_, rfl⟩
    | succ m =>
    cases f with
    | free => cases h; exact lit_more
    | range a b inc =>
      cases h
      cases m with
      | zero => exact .inl ⟨_, rfl⟩
      | succ m =>
      have low := rel_more (q := q) (m := m) .le (bound_more a num) (local_more here)
      cases x with
      | int z =>
        -- Test z < n directly, without introducing a checked subtraction in the program.
        have high := rel_more (q := q) (m := m) (if inc then .le else .lt) (local_more here) (bound_more b num)
        have eq : rel (if inc then .le else .lt) z (b.at n) = ile z (b.upper inc n) := by
          cases inc
          · change ilt z (b.at n) = ile z (b.at n - 1)
            apply Bool.eq_iff_iff.mpr
            rw [Sym.ilt_iff, Sym.ile_iff]
            omega
          · rfl
        change More _ (.ok (V.bool (rel (if inc then .le else .lt) z (b.at n)))) at high
        rw [eq] at high
        have := ite_more (x := .ok (ile (a.at n) z)) (r := .ok (ile z (b.upper inc n))) low high
        refine More.trans this (.inr ?_)
        change _ = truth (.ok (ile (a.at n) z && ile z (b.upper inc n)))
        cases ile (a.at n) z <;> rfl
      | _ =>
        rcases low with ⟨g, e⟩ | e
        · exact .inl ⟨g, ite_gap e⟩
        · exact .inl ⟨.frame "operand shape", ite_gap (e.trans rfl)⟩
    | con arms =>
      have good : Paired (fun (i, fs) (j, ts) => i = j ∧ Paired (Good q n defs k) fs ts) arms (armsOf defs t) :=
        Paired.imp (fun _ _ h => ⟨h.1, h.2.imp fun _ _ => fits_core k _ _⟩) h
      have all : ∀ {as bs}, Paired (fun (a : Nat × List Fits) (b : Nat × List Ty) => a.1 = b.1 ∧ Paired (Good q n defs k) a.2 b.2) as bs →
          (∀ b ∈ bs, b ∈ armsOf defs t) → More ((select (eval q m) x env (as.map (fun (i, fs) =>
            ((.con i (fs.map fun _ => .bind) : Pat), (none : Option Core), payload (Fits.core k (p + fs.length + 1)) fs)) ++
              [(.wild, none, stuck)])).bind fun
            | some (env', b) => eval q m env' b
            | none => bad "match") (truth (within defs (k + 1) t x)) := by
        intro as
        induction as with
        | nil => intro bs _ _; exact stuck_more
        | cons a as ih =>
          intro bs good mem
          obtain ⟨i, fs⟩ := a
          cases bs with
          | nil => exact good.elim
          | cons b bs =>
          obtain ⟨j, ts⟩ := b
          obtain ⟨⟨same, fields_⟩, later⟩ := good
          cases same
          have later := ih later fun b m => mem b (List.mem_cons_of_mem _ m)
          simp only [List.map_cons, List.cons_append, select]
          cases x with
          | con j vs =>
            rw [pat_con]
            cases e : Nat.beq i j with
            | false => exact later
            | true =>
              cases Nat.eq_of_beq_eq_true e
              simp only [ite_true]
              by_cases len : fs.length = vs.length
              · rw [binds_all len]
                rw [arm_within (mem _ List.mem_cons_self) (fields_.same_length.symm.trans len)]
                exact payload_more (P := p + fs.length) (by rw [len, nth_under]; exact num) fields_ len rfl
              · rw [binds_none len]; exact later
          | _ => exact later
      have one := local_more (q := q) (m := m) here
      change More ((eval q m env (.var 0)).bind fun v => _) _
      rcases one with ⟨g, e⟩ | e
      · rw [e]; exact .inl ⟨g, rfl⟩
      · rw [e]; exact all good fun _ m => m
    | list f =>
      simp only [Fits.like] at h
      split at h
      · rename_i u e
        have good := fits_core k f u h
        have one := local_more (q := q) (m := m) here
        change More ((elements (eval q m env (.var 0))).bind (quant true fun v => eval q m (v :: env) (Fits.core k (p + 1) f))) _
        rcases one with ⟨g, e'⟩ | e'
        · rw [e']; exact .inl ⟨g, rfl⟩
        · rw [e']
          cases x with
          | list xs =>
            have same : within defs (k + 1) t (.list xs) = allOk (within defs k u) xs := by
              cases t <;> cases e <;> rfl
            rw [same, ← quant_all]
            exact Sym.quant_more fun v => good m (p + 1) (v :: env) v num rfl
          | _ => exact .inl ⟨_, rfl⟩
      · exact h.elim

end

end F0.V11.Number
