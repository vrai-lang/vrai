import V11Constrain
import WideAbstract

/-!
# The reader without a fixed limit on a binder's domain

`V11Elab.size` refuses a binder over a type of more than `budgetSet` (4,096) values. The engine has no such
limit, so the refusal is a gap of the reader and no meaning. A claim about every size of a type needs a
reader that is not stopped there.

`readUpTo cap` is `readC` with `cap` in the place of that one number. It is no second reader:
`readWith` is `readC` with the function that lists a binder's domain as an argument, written by
`abstract_constant`, and `readUpTo_budget` says that at today's limit it is `readC`, for every graph and model.
Evaluation is not touched. Its own limit on built sets stays, so a model that builds the subsets of a
large type still has a gap there.
-/

namespace F0.V11
open Surface
open SourceSem (Gap Res)
open F0.Canonical (Coverage)

abstract_constant F0.V11.domainOf in F0.V11.readC as F0.V11.Wide

/-- `size` with `limit` for `budgetSet`. The bound of 12 on a set or the keys of a map is as it was. -/
def sizeUpTo (limit : Nat) (env : Env) : Nat → Ty → M Nat
  | 0, _ => .error .fuel
  | n + 1, t => do
    let cap := fun k => if Nat.ble k limit then pure k else throw (.frame "binder budget")
    let many := fun (ts : List Ty) => ts.foldlM (fun acc t => do cap (acc * (← sizeUpTo limit env n t))) 1
    match t with
    | .bool => pure 2
    | .range a b => cap (b + 1 - a).toNat
    | .opt t => cap (1 + (← sizeUpTo limit env n t))
    | .tuple ts => many ts
    | .data i => (← signature env i).foldlM (fun acc ts => do cap (acc + (← many (ts.map (·.2))))) 0
    | .set t => do
      let k ← sizeUpTo limit env n t
      if Nat.ble k 12 then cap (2 ^ k) else throw (.frame "binder budget")
    | .map k v => do
      let k ← sizeUpTo limit env n k
      let v ← sizeUpTo limit env n v
      if Nat.ble v 1 then pure (v ^ k) else
      if Nat.ble k 12 then cap (v ^ k) else throw (.frame "binder budget")
    | _ => throw (.frame "binder type")

def domainUpTo (limit : Nat) (env : Env) (t : Ty) : M Core := do
  let _ ← sizeUpTo limit env depth t
  pure (.lit (.list (← elementsOf env depth t)))

/-- The reader of all models, with this limit on the domain of one binder. -/
noncomputable def readUpTo (limit : Nat) : Graph → String → Except Refusal Context := Wide.readC (domainUpTo limit)

theorem sizeUpTo_budget (env : Env) : ∀ n t, sizeUpTo budgetSet env n t = size env n t
  | 0, _ => rfl
  | n + 1, t => by
    have ih : sizeUpTo budgetSet env n = size env n := funext (sizeUpTo_budget env n)
    cases t <;> simp only [sizeUpTo, size, ih]

theorem domainUpTo_budget : domainUpTo budgetSet = domainOf := by
  funext env t
  simp only [domainUpTo, domainOf, sizeUpTo_budget]

/-- At today's limit it is today's reader, for every source. -/
theorem readUpTo_budget : readUpTo budgetSet = readC :=
  (congrArg Wide.readC domainUpTo_budget).trans Wide.readC.same.symm

end F0.V11
