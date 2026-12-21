import Pipeline.Lowering.Check
import CertifiedRun.Order

/- Sound but intentionally incomplete comparison experiment. No source
   eligibility decision, row validation or receipt production here. -/
namespace B1Feas
open Pipeline Pipeline.Lowering TypedTLA

abbrev Defined (D : List Var) (ρ : ValEnv) := ∀ x ∈ D, ρ x ≠ none

theorem under {D ρ} (h : Defined D ρ) (x : Var) (v : Val) :
    Defined (x :: D) (ρ.extend x v) := by
  intro z hz
  by_cases e : z = x
  · simp [ValEnv.extend,e]
  · simpa [ValEnv.extend,e] using h z ((List.mem_cons.mp hz).resolve_left e)

-- Visit scalar subexpressions, including argument RHSs, in their own
-- scope. Reuse capture-avoiding renaming only for known bound aliases.
def scalar (D : List Var) : Expr → Expr
  | .letIn x a b => Alias.eliminateLets D (.letIn x (scalar D a) (scalar (x :: D) b))
  | .le a b => .not (.lt (scalar D b) (scalar D a))
  | .lt a b => .lt (scalar D a) (scalar D b)
  | .not a => .not (scalar D a)
  | .eq a b => .eq (scalar D a) (scalar D b)
  | .add a b => .add (scalar D a) (scalar D b)
  | .sub a b => .sub (scalar D a) (scalar D b)
  | .mul a b => .mul (scalar D a) (scalar D b)
  | .div a b => .div (scalar D a) (scalar D b)
  | .mod a b => .mod (scalar D a) (scalar D b)
  | .pair a b => .pair (scalar D a) (scalar D b)
  | .ite a b d => .ite (scalar D a) (scalar D b) (scalar D d)
  | e => e

theorem le_eval (c : Cfg) (ρ : ValEnv) (a b : Expr) :
    evalM c .empty ρ (.not (.lt b a)) = evalM c .empty ρ (.le a b) := by
  simp only [evalM]
  generalize evalM c .empty ρ a = x
  generalize evalM c .empty ρ b = y
  cases x with
  | err => cases y with
    | err => rfl
    | ok v => cases v <;> rfl
  | ok u =>
    cases y with
    | err => cases u <;> rfl
    | ok v => cases u <;> cases v <;> first | rfl | (simp only [← decide_not,Int.not_lt])

theorem scalar_eval (c : Cfg) (e : Expr) {D ρ} (h : Defined D ρ) :
    evalM c .empty ρ (scalar D e) = evalM c .empty ρ e := by
  induction e generalizing D ρ with
  | letIn x a b ia ib =>
    rw [scalar,Alias.eval_eliminateLets _ _ _ _ _ h]
    simp only [evalM,ia h]
    split
    · exact ib (under h x _)
    · rfl
  | le a b ia ib => rw [scalar,le_eval]; simp only [evalM,ia h,ib h]
  | lt a b ia ib | eq a b ia ib | add a b ia ib | sub a b ia ib
  | mul a b ia ib | div a b ia ib | mod a b ia ib | pair a b ia ib =>
    simp only [scalar,evalM,ia h,ib h]
  | not a ia => simp only [scalar,evalM,ia h]
  | ite a b d ia ib id => simp only [scalar,evalM,ia h,ib h,id h]
  | _ => rfl

def arms : Action → List Action
  | .any xs => xs
  | a => [a]

-- ModelResolve.pack drops a singleton. Keep a real empty expansion and
-- every branch of a longer list, including repeated actions.
def regroup : List Action → Action
  | [a] => a
  | xs => .any xs

theorem regroup_eval (c : Cfg) (ρ : ValEnv) (xs : List Action) :
    evalActionM c ρ (regroup xs) = evalActionsM c ρ xs := by
  match xs with
  | [] => rfl
  | [a] => simp [regroup,evalActionsM]
  | _ :: _ :: _ => rfl

-- Depth only bounds the attempt. At zero preserve the entire subtree.
def action : Nat → List Var → Action → Action
  | 0, _, a => a
  | n+1, D, .any xs => regroup (xs.flatMap fun a => arms (action n D a))
  | _+1, D, .ret e => .ret (scalar D e)
  | n+1, D, .letAct x e a => .letAct x (scalar D e) (action n (x :: D) a)
  | n+1, D, .req e a => .req (scalar D e) (action n D a)
  | _+1, _, a => a

theorem append_eval (c : Cfg) (ρ : ValEnv) (xs ys : List Action) :
    evalActionsM c ρ (xs ++ ys) =
      ((evalActionsM c ρ xs).1 ++ (evalActionsM c ρ ys).1,
       (evalActionsM c ρ xs).2 || (evalActionsM c ρ ys).2) := by
  induction xs with
  | nil => simp [evalActionsM]
  | cons x xs ih => simp only [List.cons_append,evalActionsM,ih,List.append_assoc,Bool.or_assoc]

theorem arms_eval (c : Cfg) (ρ : ValEnv) (a : Action) :
    evalActionsM c ρ (arms a) = evalActionM c ρ a := by
  cases a <;> simp [arms,evalActionsM,evalActionM]

theorem action_eval (c : Cfg) (n : Nat) (a : Action) {D ρ} (h : Defined D ρ) :
    evalActionM c ρ (action n D a) = evalActionM c ρ a := by
  induction n generalizing a D ρ with
  | zero => rfl
  | succ n ih =>
    cases a with
    | any xs =>
      rw [action,regroup_eval,evalActionM]
      induction xs with
      | nil => rfl
      | cons a xs tail =>
        simp only [List.flatMap_cons,append_eval,arms_eval,ih _ h,tail,evalActionsM]
    | ret e => simp only [action,evalActionM,scalar_eval c e h]
    | req e a => simp only [action,evalActionM,scalar_eval c e h,ih _ h]
    | letAct x e a =>
      simp only [action,evalActionM,scalar_eval c e h]
      split
      · exact ih _ (under h x _)
      · rfl
    | oneOf => rfl

end B1Feas
