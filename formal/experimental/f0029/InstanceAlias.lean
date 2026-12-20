import InstanceTypeCase

/- Imported name with a homonym in the entry unit. An alias declared in
the imported file uses the child's scope. A type given by the importing
file uses the parent's. Test the other unit with precisely the same AST. -/
namespace F0029.Instance.Case
open _root_.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
set_option Elab.async false

def imported : String × TypeExpr :=
  (book.entries.findSome? fun p =>
    match book.entries.lookup (units[1]!.pre ++ p.1) with
    | some (.alias te _) => some (p.1,te)
    | _ => none).get (by kernel_rfl)

def qualifiedName := units[1]!.pre ++ imported.1
def fromUse := units[1]!.used.any fun (u,_) =>
  u.givens.any fun | .type n .. => n.text == imported.1 | _ => false

def origin := if fromUse then 0 else 1
def other := if fromUse then 1 else 0

theorem scopedAlias :
    units.size = 2 ∧ qualifiedName ≠ imported.1 ∧
    (book.names.get? imported.1).isSome = true ∧
    book.names.get? qualifiedName = some (.alias imported.2 origin) ∧
    book.names.get? qualifiedName ≠ some (.alias imported.2 other) := by
  have aliasHit : book.entries.lookup qualifiedName = some (.alias imported.2 origin) := by kernel_rfl
  refine ⟨by kernel_rfl,of_decide_eq_true (by kernel_rfl),?_,(types.lookup _).trans aliasHit,
    types.rejectOrigin aliasHit (of_decide_eq_true (by kernel_rfl))⟩
  rw [types.lookup]
  kernel_rfl

#eval (qualifiedName,origin,other)
#print axioms scopedAlias
run_cmd Induction.audit ``scopedAlias
end F0029.Instance.Case
