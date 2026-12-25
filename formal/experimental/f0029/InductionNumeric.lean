import InductionRules

namespace F0029.Induction
open Machine TypedTLA Pipeline.SymEval

/-- A leaf has already evaluated to an integer. The equation against
`Term.evalIn` checks that fact. Every internal operation must succeed
separately, even when its result cancels in a larger expression. -/
inductive IntExpr where
  | read (z : Int)
  | op (f : Int → Int → Int) (left right : IntExpr)
  | narrow (arg : IntExpr)

namespace IntExpr

def value : IntExpr → Int
  | .read z => z
  | .op f a b => f a.value b.value
  | .narrow a => a.value

def valid : IntExpr → Prop
  | .read _ => True
  | .op f a b => a.valid ∧ b.valid ∧ fits (f a.value b.value)
  | .narrow a => a.valid ∧ 0 ≤ a.value

def eval : IntExpr → EvalRes
  | .read z => .ok (.int z)
  | .op f a b =>
    match a.eval, b.eval with
    | .ok (.int x), .ok (.int y) => Raw.literal (f x y)
    | _, _ => .err
  | .narrow a =>
    match a.eval with
    | .ok v => Raw.nonnegative v
    | .err => .err

theorem cases_eval (a : IntExpr) :
    (a.valid ∧ a.eval = .ok (.int a.value)) ∨ (¬a.valid ∧ a.eval = .err) := by
  induction a with
  | read z => exact .inl ⟨trivial, rfl⟩
  | op f a b ha hb =>
    rcases ha with ⟨ha, ea⟩ | ⟨ha, ea⟩ <;> rcases hb with ⟨hb, eb⟩ | ⟨hb, eb⟩ <;>
      simp [valid, value, eval, ea, eb, ha, hb, Raw.literal, fits]
    omega
  | narrow a h =>
    rcases h with ⟨h,e⟩ | ⟨h,e⟩ <;> simp [valid, value, eval, e, h, Raw.nonnegative]
    omega

theorem succeeds {a : IntExpr} (h : a.valid) : a.eval = .ok (.int a.value) :=
  (a.cases_eval.resolve_right (fun p => p.1 h)).2

def less (a b : IntExpr) : EvalRes :=
  match a.eval, b.eval with
  | .ok (.int x), .ok (.int y) => .ok (.bool (decide (x < y)))
  | _, _ => .err

def equal (a b : IntExpr) : EvalRes :=
  match a.eval, b.eval with
  | .ok x, .ok y => .ok (.bool (decide (x = y)))
  | _, _ => .err

theorem less_ok (a b : IntExpr) (r : Bool) :
    a.less b = .ok (.bool r) ↔ a.valid ∧ b.valid ∧ (if r then a.value < b.value else ¬a.value < b.value) := by
  rcases a.cases_eval with ⟨ha,ea⟩ | ⟨ha,ea⟩ <;> rcases b.cases_eval with ⟨hb,eb⟩ | ⟨hb,eb⟩ <;>
    cases r <;> simp [less, ha, hb, ea, eb]

theorem equal_ok (a b : IntExpr) (r : Bool) :
    a.equal b = .ok (.bool r) ↔ a.valid ∧ b.valid ∧ (if r then a.value = b.value else a.value ≠ b.value) := by
  rcases a.cases_eval with ⟨ha,ea⟩ | ⟨ha,ea⟩ <;> rcases b.cases_eval with ⟨hb,eb⟩ | ⟨hb,eb⟩ <;>
    cases r <;> simp [equal, ha, hb, ea, eb]

end IntExpr

/-- Both outcomes carry success. Negating a fault never proves a test. -/
theorem not_ok (a : EvalRes) (b : Bool) :
    notR a = .ok (.bool b) ↔ a = .ok (.bool (!b)) := by
  cases a with
  | err => simp [notR]
  | ok v => cases v <;> cases b <;> simp [notR]

theorem and_false_ok (a b : EvalRes) :
    andR a b = .ok (.bool false) ↔
      a = .ok (.bool false) ∨ (a = .ok (.bool true) ∧ b = .ok (.bool false)) := by
  unfold andR
  split <;> simp_all
  split <;> simp_all

theorem both_false_ok (a b : EvalRes) :
    onBoth a b = .ok (.bool false) ↔
      a = .ok (.bool false) ∨ (a = .ok (.bool true) ∧ b = .ok (.bool false)) := by
  unfold onBoth
  split <;> simp_all

theorem or_true_ok (a b : EvalRes) :
    orR a b = .ok (.bool true) ↔
      a = .ok (.bool true) ∨ (a = .ok (.bool false) ∧ b = .ok (.bool true)) := by
  unfold orR
  split <;> simp_all
  split <;> simp_all

theorem or_false_ok (a b : EvalRes) :
    orR a b = .ok (.bool false) ↔ a = .ok (.bool false) ∧ b = .ok (.bool false) := by
  unfold orR
  split <;> simp_all
  split <;> simp_all

theorem imp_true_ok (a b : EvalRes) :
    impR a b = .ok (.bool true) ↔
      a = .ok (.bool false) ∨ (a = .ok (.bool true) ∧ b = .ok (.bool true)) := by
  unfold impR
  split <;> simp_all
  split <;> simp_all

theorem imp_false_ok (a b : EvalRes) :
    impR a b = .ok (.bool false) ↔ a = .ok (.bool true) ∧ b = .ok (.bool false) := by
  unfold impR
  split <;> simp_all
  split <;> simp_all

theorem checkedGuard {P : Val → Prop} {a : EvalRes} {out : Outcomes}
    (ok : a = .ok (.bool true) ∨ a = .ok (.bool false))
    (step : a = .ok (.bool true) → AllResults P out) :
    AllResults P (reqR a out) := by
  rcases ok with h | h
  · rw [h]
    exact step h
  · rw [h]
    exact AllResults.empty

end F0029.Induction
