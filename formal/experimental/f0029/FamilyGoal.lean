import FamilyArm
import FamilyPredicateEntry

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def goalRef := syntaxHeader.invs.head (of_decide_eq_true (by kernel_rfl))
def goalHeader := (source methods goalRef).get (by kernel_rfl)

def goalCx (s : Check.St) := nextCx s (key goalRef) goalHeader.2.name.text

theorem resolveRequest {r : Frame.Ref} {f : _root_.Surface.FnItem} {s : Check.St} {xs : List Ident}
    (tables : TranslationState s (declared xs))
    (book : entriesAt s = annotations xs)
    (res : (annotations xs).res (site r) = some (.fn (key r)))
    (decl : signature schema.names stateId methods r = some (.fn [.def_ stateId] .bool))
    (defn : (source methods r).map (fun h => (h.2,0)) = some (f,0)) :
    refFn s r.expr = .ok (f,0,key r) := by
  have recd : s.resAt.get? (site r) = some (.fn (key r)) := by
    change (entriesAt s).res (site r) = _
    rw [book,res]
  have defn : s.fnDefs.get? (key r) = some (f,0) := by
    rw [tables.definitions,((tablesAt xs).hit decl).2,defn]
  unfold site at recd
  simp only [refFn,pathKey,refPath,Frame.Ref.expr,Bind.bind,Except.bind,pure,Except.pure,recd,defn]

theorem findGoal {s : Check.St} {xs : List Ident}
    (tables : TranslationState s (declared xs))
    (book : entriesAt s = annotations xs) :
    refFn s goalRef.expr = .ok (goalHeader.2,0,key goalRef) :=
  resolveRequest tables book (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)

run_cmd audit ``resolveRequest
end F0029.Induction.Run
