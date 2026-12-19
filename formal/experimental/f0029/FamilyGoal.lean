import FamilyArm
import FamilyPredicateEntry

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def goalRef := header.invs.head (of_decide_eq_true (by kernel_rfl))
def goalHeader := (source methods goalRef).get (by kernel_rfl)

def goalCx (s : Check.St) := nextCx s (key goalRef) goalHeader.2.name.text

theorem onlyRequest : header.invs = [goalRef] := by kernel_rfl

theorem findGoal {s : Check.St} {xs : List Ident}
    (tables : TranslationState s (declared xs))
    (book : entriesAt s = annotations xs) :
    refFn s goalRef.expr = .ok (goalHeader.2,0,key goalRef) := by
  have recd : s.resAt.get? (site goalRef) = some (.fn (key goalRef)) := by
    change (entriesAt s).res (site goalRef) = _
    rw [book]
    kernel_rfl
  have decl : signature schema.names stateId methods goalRef =
      some (.fn [.def_ stateId] .bool) := by kernel_rfl
  have defn : s.fnDefs.get? (key goalRef) = some (goalHeader.2,0) := by
    rw [tables.definitions,((tablesAt xs).hit decl).2]
    kernel_rfl
  unfold site at recd
  simp only [refFn,pathKey,refPath,Frame.Ref.expr,Bind.bind,Except.bind,pure,Except.pure,recd,defn]

end F0029.Induction.Run
