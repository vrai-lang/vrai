import DerivedInit
import FamilyRequestList

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2250000
set_option Elab.async false


open Bridge.Generated

abbrev TestTerm := Tm .empty SelfEnv .bool

theorem nextRequest {r : Frame.Ref} {rs : List Frame.Ref} {n : Nat}
    {f : _root_.Surface.FnItem} {s : Check.St} {e p} {t : TestTerm} {ts : List TestTerm}
    (a : Ready (stepCx s) (labels n))
    (res : (annotations (labels n)).res (site r) = some (.fn (key r)))
    (decl : signature schema.names stateId methods r = some (.fn [.def_ stateId] .bool))
    (defn : (source methods r).map (fun h => (h.2,0)) = some (f,0))
    (name : f.name.text = r.member.text)
    (self : f.selfParam.isSome = true) (params : f.params = [])
    (shape : f.body = .mk [] e p)
    (body : Family.Decl.Term (nextCx s (key r) f.name.text) 998 e t)
    (rest : RequestList s stateShape rs ts) :
    RequestList s stateShape (r :: rs) (t :: ts) := by
  have recd : s.resAt.get? (site r) = some (.fn (key r)) := by
    change (entriesAt (stepCx s).st).res (site r) = _
    rw [a.book,res]
  have get : (stepCx s).st.fnDefs.get? (key r) = some (f,0) := by
    rw [a.tables.definitions,((tablesAt (labels n)).hit decl).2,defn]
  have found : refFn s r.expr = .ok (f,0,key r) := by
    change s.fnDefs.get? (key r) = _ at get
    unfold site at recd
    simp only [refFn,pathKey,refPath,Frame.Ref.expr,Bind.bind,Except.bind,pure,Except.pure,recd,get]
  refine RequestList.cons found name ?_ rest
  rw [pred_enter f found a.tables.effects self params shape]
  exact bool_block body

attribute [local irreducible] Family.Decl.Term BlockAct

noncomputable def derivedPredicates (n : Nat) (s : Check.St) (r : Ready (stepCx s) (labels n)) :
    {ts : List TestTerm // RequestList s stateShape syntaxHeader.invs ts} := by
  apply Subtype.mk
  repeat' first
    | exact RequestList.nil
    | apply nextRequest r
    | readLeaf
  all_goals synthTerm r
  all_goals try readLeaf

theorem testsShape (n : Nat) (s : Check.St) (r : Ready (stepCx s) (labels n)) :
    (derivedPredicates n s r).val.map (·.e) = (candidate n).invs := by domain_shape

#print axioms derivedPredicates
#print axioms testsShape
run_cmd audit ``derivedPredicates
run_cmd audit ``testsShape
end F0029.Induction.Run
