import SpecializationTree

/-! The first loop of Surface.Check.ifExprAt consumes all immediate guards
and needs one more iteration to recognize the terminal expression. -/
namespace Independence.Chain
open Surface Check Body

structure Arm where
  guard : Expr
  body : Expr
  blockSpan : Span
  span : Span

abbrev Branch := Expr × Block

def Arm.branch (a : Arm) : Branch := (a.guard,.mk [] a.body a.blockSpan)

def Arm.wrap (a : Arm) (rest : Expr) : Expr :=
  .mk (.if_ a.guard a.branch.2 (some rest)) a.span

def chain (arms : List Arm) (last : Expr) := arms.foldr Arm.wrap last

abbrev Cursor := Array Branch × Array Span × Expr × Bool

/-- The loop body, matched definitionally against the production equation. -/
def scanStep (_ : Nat) (q : Cursor) : M (ForInStep Cursor) := do
  let (bs,ns,cur,done) := q
  match cur.k with
  | .if_ c b o =>
    let some o := o | err cur.sp "an `if` that has a value needs an `else`"
    if !bs.isEmpty then return .yield (bs.push (c,b),ns.push cur.sp,o,done)
    else return .yield (bs.push (c,b),ns,o,done)
  | _ => return .done (bs,ns,cur,true)

def scanned (bs : List Branch) (ns : List Span) (as' : List Arm) (last : Expr) (done : Bool) :
    Cursor := ((bs ++ as'.map Arm.branch).toArray,(ns ++ as'.map Arm.span).toArray,last,done)

private theorem scanTail {last e : Expr} (term : End last e) (arms : List Arm)
    (i fuel : Nat) (room : arms.length ≤ fuel) (bs : List Branch) (ne : bs ≠ [])
    (ns : List Span) :
    forIn (List.range' i fuel) (bs.toArray,ns.toArray,chain arms last,false) scanStep =
      pure (scanned bs ns arms last (decide (arms.length < fuel))) := by
  induction arms generalizing i fuel bs ns with
  | nil =>
    cases fuel with
    | zero => simp [chain,scanned]
    | succ n =>
      rw [List.range'_succ,List.forIn_cons]
      cases term <;> simp [scanStep,chain,Expr.k,scanned]
  | cons a rest ih =>
    cases fuel with
    | zero => simp at room
    | succ n =>
      rw [List.range'_succ,List.forIn_cons]
      have step : scanStep i (bs.toArray,ns.toArray,chain (a :: rest) last,false) =
          pure (.yield ((bs ++ [a.branch]).toArray,(ns ++ [a.span]).toArray,chain rest last,false)) := by
        simp [chain,Arm.wrap,Expr.k,Expr.sp,Arm.branch,scanStep,ne]
      rw [step,pure_bind]
      have h := ih (i+1) n (by simpa using room) (bs ++ [a.branch]) (by simp) (ns ++ [a.span])
      simpa [scanned] using h

theorem scan {last e : Expr} (term : End last e) (a : Arm) (rest : List Arm)
    (fuel : Nat) (room : rest.length ≤ fuel) :
    forIn [:fuel+1] (#[],#[],chain (a :: rest) last,false) scanStep =
      pure (scanned [a.branch] [] rest last (decide (rest.length < fuel))) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  rw [List.range'_succ,List.forIn_cons]
  have step : scanStep 0 (#[],#[],chain (a :: rest) last,false) =
      pure (.yield (#[a.branch],#[],chain rest last,false)) := rfl
  rw [step,pure_bind]
  exact scanTail term rest 1 fuel room [a.branch] (by simp) []

/-- Rewrite a loop inside the production equation without reducing the rest
of the checker, even when the loop limit is a large numeral. -/
theorem afterPure {α β : Type} {s : St} {x : M α} {v : α} {f : α → M β}
    {res : Except Diag (β × St)} (h : x = pure v) (next : (f v).run s = res) :
    (x >>= f).run s = res := by rw [h,pure_bind]; exact next

/-- With exactly enough rounds for the guards, the real checker times out
before checking any guard. This is distinct from a translation error. -/
theorem exhausted {last e : Expr} (term : End last e) (a : Arm) (rest : List Arm)
    (limit : rest.length + 1 = checkDepth) (n : Nat) (t : Ty) (s : St) :
    (ifExprAt (n+1) (chain (a :: rest) last) (some t)).run s =
      .error { span := default, msg := "check: a loop ran past checkDepth rounds" } := by
  have step := scan term a rest rest.length (Nat.le_refl _)
  rw [limit,decide_eq_false (Nat.lt_irrefl _)] at step
  rw [ifExprAt.eq_def]
  dsimp only
  refine afterPure step ?_
  rfl

end Independence.Chain
