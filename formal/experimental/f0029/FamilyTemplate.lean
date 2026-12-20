import FamilyOutcomes
import Pipeline.Lowering.AEq
import Pipeline.SymEval

/-!
# Domain templates

A family's elaborated terms and its translated terms depend on the instance size `n` only
through the actor domain. Abstract that domain to a variable, compare the two templates once
with the proved checker (`aeqA`, `aeqE`), and substitute the domain back (`eval_substA`,
`eval_subst`). Proved once for every family.

`abstr` proposes a template from a small instance. Each family independently checks
`term n = substA x (atoms (range n)) template` for every `n` in the kernel.
-/

namespace F0029.Family.Template
open TypedTLA Pipeline.Lowering

/-- `d` for the free occurrences of `x`. A binder of `x` stops it. Every use substitutes a
closed `d`, so no binder captures it. -/
def subst (x : Var) (d : Expr) : Expr → Expr
  | .var y => if y = x then d else .var y
  | .not a => .not (subst x d a)
  | .and a b => .and (subst x d a) (subst x d b)
  | .or a b => .or (subst x d a) (subst x d b)
  | .imp a b => .imp (subst x d a) (subst x d b)
  | .ite a b e => .ite (subst x d a) (subst x d b) (subst x d e)
  | .eq a b => .eq (subst x d a) (subst x d b)
  | .add a b => .add (subst x d a) (subst x d b)
  | .sub a b => .sub (subst x d a) (subst x d b)
  | .mul a b => .mul (subst x d a) (subst x d b)
  | .div a b => .div (subst x d a) (subst x d b)
  | .mod a b => .mod (subst x d a) (subst x d b)
  | .lt a b => .lt (subst x d a) (subst x d b)
  | .le a b => .le (subst x d a) (subst x d b)
  | .bvArith m op a b => .bvArith m op (subst x d a) (subst x d b)
  | .bvDivRem r a b => .bvDivRem r (subst x d a) (subst x d b)
  | .bvBitwise op a b => .bvBitwise op (subst x d a) (subst x d b)
  | .bvNot a => .bvNot (subst x d a)
  | .bvCmp t a b => .bvCmp t (subst x d a) (subst x d b)
  | .bvCast s w a => .bvCast s w (subst x d a)
  | .bvToInt a => .bvToInt (subst x d a)
  | .letIn y a b => .letIn y (subst x d a) (if y = x then b else subst x d b)
  | .pair a b => .pair (subst x d a) (subst x d b)
  | .fst a => .fst (subst x d a)
  | .snd a => .snd (subst x d a)
  | .inl a => .inl (subst x d a)
  | .inr a => .inr (subst x d a)
  | .matchSum s y l z r =>
    .matchSum (subst x d s) y (if y = x then l else subst x d l) z
      (if z = x then r else subst x d r)
  | .setInsert a b => .setInsert (subst x d a) (subst x d b)
  | .rangeSet a b => .rangeSet (subst x d a) (subst x d b)
  | .mem a b => .mem (subst x d a) (subst x d b)
  | .setUnion a b => .setUnion (subst x d a) (subst x d b)
  | .setInter a b => .setInter (subst x d a) (subst x d b)
  | .setDiff a b => .setDiff (subst x d a) (subst x d b)
  | .setCard a => .setCard (subst x d a)
  | .bigUnion a => .bigUnion (subst x d a)
  | .powerset a => .powerset (subst x d a)
  | .setMaps a b => .setMaps (subst x d a) (subst x d b)
  | .mapIdx a b => .mapIdx (subst x d a) (subst x d b)
  | .mapUpdate a b e => .mapUpdate (subst x d a) (subst x d b) (subst x d e)
  | .mapDom a => .mapDom (subst x d a)
  | .seqSingle a => .seqSingle (subst x d a)
  | .head a => .head (subst x d a)
  | .tail a => .tail (subst x d a)
  | .seqAppend a b => .seqAppend (subst x d a) (subst x d b)
  | .seqLen a => .seqLen (subst x d a)
  | .seqIdx a b => .seqIdx (subst x d a) (subst x d b)
  | .seqSlice a b e => .seqSlice (subst x d a) (subst x d b) (subst x d e)
  | .forallIn y a b => .forallIn y (subst x d a) (if y = x then b else subst x d b)
  | .existsIn y a b => .existsIn y (subst x d a) (if y = x then b else subst x d b)
  | .comp y a p b =>
    .comp y (subst x d a) (if y = x then p else subst x d p) (if y = x then b else subst x d b)
  | .mapOf y a b => .mapOf y (subst x d a) (if y = x then b else subst x d b)
  | .choose y a b => .choose y (subst x d a) (if y = x then b else subst x d b)
  | .call f a => .call f (subst x d a)
  | .letRec f y b e => .letRec f y (if y = x then b else subst x d b) (subst x d e)
  | .boolLit b => .boolLit b
  | .intLit n => .intLit n
  | .atomLit a => .atomLit a
  | .bvLit s w v => .bvLit s w v
  | .setEmpty => .setEmpty
  | .seqEmpty => .seqEmpty
  | .mapEmpty => .mapEmpty

mutual
def substA (x : Var) (d : Expr) : Action → Action
  | .ret e => .ret (subst x d e)
  | .req p a => .req (subst x d p) (substA x d a)
  | .any bs => .any (substAs x d bs)
  | .letAct y e a => .letAct y (subst x d e) (if y = x then a else substA x d a)
  | .oneOf y e a => .oneOf y (subst x d e) (if y = x then a else substA x d a)
def substAs (x : Var) (d : Expr) : List Action → List Action
  | [] => []
  | a :: as => substA x d a :: substAs x d as
end

/-- Every subterm equal to `d` replaced by the variable `x`. -/
def abstr (x : Var) (d : Expr) (e : Expr) : Expr :=
  if e = d then .var x else
  match e with
  | .not a => .not (abstr x d a)
  | .and a b => .and (abstr x d a) (abstr x d b)
  | .or a b => .or (abstr x d a) (abstr x d b)
  | .imp a b => .imp (abstr x d a) (abstr x d b)
  | .ite a b c => .ite (abstr x d a) (abstr x d b) (abstr x d c)
  | .eq a b => .eq (abstr x d a) (abstr x d b)
  | .add a b => .add (abstr x d a) (abstr x d b)
  | .sub a b => .sub (abstr x d a) (abstr x d b)
  | .mul a b => .mul (abstr x d a) (abstr x d b)
  | .div a b => .div (abstr x d a) (abstr x d b)
  | .mod a b => .mod (abstr x d a) (abstr x d b)
  | .lt a b => .lt (abstr x d a) (abstr x d b)
  | .le a b => .le (abstr x d a) (abstr x d b)
  | .bvArith m op a b => .bvArith m op (abstr x d a) (abstr x d b)
  | .bvDivRem r a b => .bvDivRem r (abstr x d a) (abstr x d b)
  | .bvBitwise op a b => .bvBitwise op (abstr x d a) (abstr x d b)
  | .bvNot a => .bvNot (abstr x d a)
  | .bvCmp t a b => .bvCmp t (abstr x d a) (abstr x d b)
  | .bvCast s w a => .bvCast s w (abstr x d a)
  | .bvToInt a => .bvToInt (abstr x d a)
  | .letIn y a b => .letIn y (abstr x d a) (abstr x d b)
  | .pair a b => .pair (abstr x d a) (abstr x d b)
  | .fst a => .fst (abstr x d a)
  | .snd a => .snd (abstr x d a)
  | .inl a => .inl (abstr x d a)
  | .inr a => .inr (abstr x d a)
  | .matchSum s y l z r => .matchSum (abstr x d s) y (abstr x d l) z (abstr x d r)
  | .setInsert a b => .setInsert (abstr x d a) (abstr x d b)
  | .rangeSet a b => .rangeSet (abstr x d a) (abstr x d b)
  | .mem a b => .mem (abstr x d a) (abstr x d b)
  | .setUnion a b => .setUnion (abstr x d a) (abstr x d b)
  | .setInter a b => .setInter (abstr x d a) (abstr x d b)
  | .setDiff a b => .setDiff (abstr x d a) (abstr x d b)
  | .setCard a => .setCard (abstr x d a)
  | .bigUnion a => .bigUnion (abstr x d a)
  | .powerset a => .powerset (abstr x d a)
  | .setMaps a b => .setMaps (abstr x d a) (abstr x d b)
  | .mapIdx a b => .mapIdx (abstr x d a) (abstr x d b)
  | .mapUpdate a b c => .mapUpdate (abstr x d a) (abstr x d b) (abstr x d c)
  | .mapDom a => .mapDom (abstr x d a)
  | .seqSingle a => .seqSingle (abstr x d a)
  | .head a => .head (abstr x d a)
  | .tail a => .tail (abstr x d a)
  | .seqAppend a b => .seqAppend (abstr x d a) (abstr x d b)
  | .seqLen a => .seqLen (abstr x d a)
  | .seqIdx a b => .seqIdx (abstr x d a) (abstr x d b)
  | .seqSlice a b c => .seqSlice (abstr x d a) (abstr x d b) (abstr x d c)
  | .forallIn y a b => .forallIn y (abstr x d a) (abstr x d b)
  | .existsIn y a b => .existsIn y (abstr x d a) (abstr x d b)
  | .comp y a p b => .comp y (abstr x d a) (abstr x d p) (abstr x d b)
  | .mapOf y a b => .mapOf y (abstr x d a) (abstr x d b)
  | .choose y a b => .choose y (abstr x d a) (abstr x d b)
  | .call f a => .call f (abstr x d a)
  | .letRec f y b c => .letRec f y (abstr x d b) (abstr x d c)
  | e => e

mutual
def abstrA (x : Var) (d : Expr) : Action → Action
  | .ret e => .ret (abstr x d e)
  | .req p a => .req (abstr x d p) (abstrA x d a)
  | .any bs => .any (abstrAs x d bs)
  | .letAct y e a => .letAct y (abstr x d e) (abstrA x d a)
  | .oneOf y e a => .oneOf y (abstr x d e) (abstrA x d a)
def abstrAs (x : Var) (d : Expr) : List Action → List Action
  | [] => []
  | a :: as => abstrA x d a :: abstrAs x d as
end

/-! ### Substitution preserves evaluation -/

theorem extend_same (ρ : ValEnv) (x : Var) (a b : Val) :
    (ρ.extend x a).extend x b = ρ.extend x b := by
  funext y
  simp only [ValEnv.extend]
  split <;> rfl

theorem extend_comm (ρ : ValEnv) {x y : Var} (h : y ≠ x) (a b : Val) :
    (ρ.extend x a).extend y b = (ρ.extend y b).extend x a := by
  funext z
  simp only [ValEnv.extend]
  by_cases hy : z = y <;> by_cases hx : z = x <;> simp_all

section
variable {c : Cfg} {x : Var} {d : Expr} {V : Val}

theorem under {b : Expr} (ih : ∀ δ ρ, evalM c δ ρ (subst x d b) = evalM c δ (ρ.extend x V) b)
    (y : Var) (δ : FnEnv) (ρ : ValEnv) (w : Val) :
    evalM c δ (ρ.extend y w) (if y = x then b else subst x d b) =
      evalM c δ ((ρ.extend x V).extend y w) b := by
  by_cases h : y = x
  · subst h
    rw [ite_eq_left rfl, extend_same]
  · rw [ite_eq_right h, ih, extend_comm _ h]

theorem eval_subst (hd : ∀ δ ρ, evalM c δ ρ d = .ok V) :
    ∀ (e : Expr) (δ : FnEnv) (ρ : ValEnv),
      evalM c δ ρ (subst x d e) = evalM c δ (ρ.extend x V) e := by
  intro e
  induction e with
  | var y =>
    intro δ ρ
    by_cases h : y = x
    · subst h
      simp [subst, hd, evalM, ValEnv.extend]
    · simp [subst, h, evalM, ValEnv.extend]
  | letIn y a b iha ihb | forallIn y a b iha ihb | existsIn y a b iha ihb
  | mapOf y a b iha ihb | choose y a b iha ihb =>
    intro δ ρ
    simp only [subst, evalM, iha, under ihb]
  | matchSum s y l z r ihs ihl ihr =>
    intro δ ρ
    simp only [subst, evalM, ihs, under ihl, under ihr]
  | comp y a p b iha ihp ihb =>
    intro δ ρ
    simp only [subst, evalM, iha, under ihp, under ihb]
  | letRec f y b e ihb ihe =>
    intro δ ρ
    simp only [subst, evalM, ihe, under ihb]
  | _ => intros; simp only [subst, evalM, *]

theorem underA {a : Action} (ih : ∀ ρ, evalActionM c ρ (substA x d a) = evalActionM c (ρ.extend x V) a)
    (y : Var) (ρ : ValEnv) (w : Val) :
    evalActionM c (ρ.extend y w) (if y = x then a else substA x d a) =
      evalActionM c ((ρ.extend x V).extend y w) a := by
  by_cases h : y = x
  · subst h
    rw [ite_eq_left rfl, extend_same]
  · rw [ite_eq_right h, ih, extend_comm _ h]

mutual
theorem eval_substA (hd : ∀ δ ρ, evalM c δ ρ d = .ok V) :
    ∀ (a : Action) (ρ : ValEnv), evalActionM c ρ (substA x d a) = evalActionM c (ρ.extend x V) a
  | .ret e, ρ => by simp only [substA, evalActionM, eval_subst hd]
  | .req p a, ρ => by simp only [substA, evalActionM, eval_subst hd, eval_substA hd a]
  | .any bs, ρ => by
    simp only [substA, evalActionM]
    exact eval_substAs hd bs ρ
  | .letAct y e a, ρ => by
    simp only [substA, evalActionM, eval_subst hd, underA (eval_substA hd a)]
  | .oneOf y e a, ρ => by
    simp only [substA, evalActionM, eval_subst hd, underA (eval_substA hd a)]
theorem eval_substAs (hd : ∀ δ ρ, evalM c δ ρ d = .ok V) :
    ∀ (bs : List Action) (ρ : ValEnv),
      evalActionsM c ρ (substAs x d bs) = evalActionsM c (ρ.extend x V) bs
  | [], _ => rfl
  | a :: as, ρ => by
    simp only [substAs, evalActionsM, eval_substA hd a, eval_substAs hd as]
end

/-! ### Ordered alternatives

The evidence emitter makes a right-associated binary choice. The production
translator keeps one list per choice. Regroup each list in place, even under
binders. Neither the candidate list nor the accumulated fault may change.
-/

def group : List Action → Action
  | [] => .any []
  | [a] => a
  | a :: b :: rest => .any [a, group (b :: rest)]

theorem group_eval (c : Cfg) (ρ : ValEnv) :
    ∀ as, evalActionM c ρ (group as) = evalActionsM c ρ as
  | [] => by rw [group, evalActionM]
  | [a] => by simp [group, evalActionsM]
  | a :: b :: rest => by
    rw [group, evalActionM, evalActionsM, evalActionsM, evalActionsM,
      group_eval c ρ (b :: rest)]
    simp only [evalActionsM, List.append_nil, Bool.or_false]

mutual
def ordered : Action → Action
  | .ret e => .ret e
  | .req e a => .req e (ordered a)
  | .letAct x e a => .letAct x e (ordered a)
  | .oneOf x e a => .oneOf x e (ordered a)
  | .any as => group (orderedList as)
def orderedList : List Action → List Action
  | [] => []
  | a :: as => ordered a :: orderedList as
end

mutual
theorem ordered_eval (c : Cfg) :
    ∀ (a : Action) (ρ : ValEnv), evalActionM c ρ (ordered a) = evalActionM c ρ a
  | .ret _, _ => rfl
  | .req e a, ρ => by simp only [ordered, evalActionM, ordered_eval c a]
  | .letAct x e a, ρ => by simp only [ordered, evalActionM, ordered_eval c a]
  | .oneOf x e a, ρ => by simp only [ordered, evalActionM, ordered_eval c a]
  | .any as, ρ => by rw [ordered, group_eval, orderedList_eval c as, evalActionM]
theorem orderedList_eval (c : Cfg) :
    ∀ (as : List Action) (ρ : ValEnv), evalActionsM c ρ (orderedList as) = evalActionsM c ρ as
  | [], _ => rfl
  | a :: as, ρ => by simp only [orderedList, evalActionsM, ordered_eval c a, orderedList_eval c as]
end

def checkAction (c : Cfg) (D : List Var) (s t : Action) :=
  aeqA c D [] (ordered s) (ordered t)

def checkPreds (c : Cfg) (D : List Var) : List Expr → List Expr → Bool
  | [], [] => true
  | s :: ss, t :: ts => aeqE c D [] s t && checkPreds c D ss ts
  | _, _ => false

/-! ### Accepted templates agree -/

/-- Two actions that substitute one closed domain into templates the checker accepts, with the
elaborated template on the left, have the same candidates and fault flag. -/
theorem outcomes {D : List Var} (hd : ∀ δ ρ, evalM c δ ρ d = .ok V) {s t : Action}
    (check : checkAction c D s t = true) {ρ : ValEnv} (hD : ∀ z ∈ D, ρ.extend x V z ≠ none) :
    evalActionM c ρ (substA x d t) = evalActionM c ρ (substA x d s) := by
  rw [eval_substA hd, eval_substA hd]
  rw [← ordered_eval c t, ← ordered_eval c s]
  exact (aeqA_sound _ _ check (agree_nil _ hD)).symm

/-- The same for one expression. -/
theorem values {D : List Var} (hd : ∀ δ ρ, evalM c δ ρ d = .ok V) {s t : Expr}
    (check : aeqE c D [] s t = true) {δ : FnEnv} {ρ : ValEnv}
    (hD : ∀ z ∈ D, ρ.extend x V z ≠ none) :
    evalM c δ ρ (subst x d t) = evalM c δ ρ (subst x d s) := by
  rw [eval_subst hd, eval_subst hd]
  exact (aeqE_sound _ _ check (agree_nil _ hD)).symm

theorem readings {D : List Var} (hd : ∀ δ ρ, evalM c δ ρ d = .ok V) {ss ts : List Expr}
    (check : checkPreds c D ss ts = true) {δ : FnEnv} {ρ : ValEnv}
    (hD : ∀ z ∈ D, ρ.extend x V z ≠ none) :
    (ts.map (subst x d)).map (evalM c δ ρ) = (ss.map (subst x d)).map (evalM c δ ρ) := by
  induction ss generalizing ts with
  | nil => cases ts <;> simp [checkPreds] at *
  | cons s ss ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [checkPreds, Bool.and_eq_true] at check
      obtain ⟨head, tail⟩ := check
      simp only [List.map_cons, values hd head hD, ih tail]

end

theorem defined_self (v V : Val) (x : Var) :
    ∀ z ∈ ["self", x], ((Pipeline.Model.env v).extend x V) z ≠ none := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  simp only [Pipeline.Model.env, ValEnv.extend]
  by_cases hx : z = x
  · simp [hx]
  · have self : z = "self" := hz.resolve_right hx
    subst self
    split <;> simp_all

theorem defined_closed (V : Val) (x : Var) :
    ∀ z ∈ [x], (ValEnv.extend (fun _ => none) x V) z ≠ none := by
  intro z hz
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  subst hz
  simp [ValEnv.extend]

/-! ### The translated side at every size -/

theorem actorSet_e {Φ Γ} (n : Nat) :
    (Decl.actorSet (Φ := Φ) (Γ := Γ) n).e = Machine.atoms (List.range n) :=
  Decl.actor_elements _

open Lean Meta Elab Tactic in
/-- Unfold to `TypedTLA` constructors, leaving each `actorSet` folded. -/
partial def expose (e : Lean.Expr) : MetaM Lean.Expr := do
  let w ← whnf e
  let fn := w.getAppFn
  let .const name _ := fn | return e
  let some (.ctorInfo _) := (← getEnv).find? name | return e
  let args ← w.getAppArgs.mapM fun a => do
    let ty ← whnf (← inferType a)
    if ty.isConstOf ``TypedTLA.Expr || ty.isConstOf ``TypedTLA.Action ||
        ty.isAppOfArity ``List 1 then expose a else pure a
  return mkAppN fn args

open Lean Meta Elab Tactic in
/-- Closes `term n = substA x (atoms (range n)) template` (or `subst`) for a translated
`term`: unfold it with the actor domain folded, rewrite each domain to `atoms`, then let the
kernel compare. -/
elab "domain_shape" : tactic => do
  let g ← getMainGoal
  let some (_, lhs, rhs) := (← instantiateMVars (← g.getType)).eq?
    | throwError "domain_shape: the goal is not an equation"
  let lhs' ← withTransparency .all <| withCanUnfoldPred
    (fun cfg info =>
      if info.name == ``F0029.Family.Decl.actorSet then pure false else canUnfoldDefault cfg info)
    (expose lhs)
  let g' ← g.replaceTargetDefEq (← mkEq lhs' rhs)
  replaceMainGoal [g']
  evalTactic (← `(tactic| try simp only [actorSet_e]))
  evalTactic (← `(tactic| kernel_rfl))

#print axioms eval_substA
#print axioms ordered_eval
#print axioms outcomes
#print axioms readings
run_cmd Induction.audit ``ordered_eval
run_cmd Induction.audit ``eval_substA
run_cmd Induction.audit ``outcomes
run_cmd Induction.audit ``readings
end F0029.Family.Template
