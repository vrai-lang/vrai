import InstanceCallCase

/- Keep every signature, name and origin. Replace only the add body by
the update body. The first require now tests a different condition. -/
namespace F0029.Instance.Case
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (headers)
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

private def methodAt (k : String) := Calls.locate (items.flatMap headers) k
private def addItem := ((methodAt "State::add").get (by kernel_rfl)).2
private def updateItem := ((methodAt "State::update").get (by kernel_rfl)).2

private def firstTest : Option (FnItem × Nat) → Option BinaryOp
  | some (f,_) => match f.body with
    | .mk (.require (.mk (.binary op _ _) _) _ :: _) _ _ => some op
    | _ => none
  | none => none

def replaced (s : St) : St :=
  {s with fnDefs := s.fnDefs.insert "State::add" ({addItem with body := updateItem.body},0)}

private theorem changed (s : St) :
    firstTest ((replaced s).fnDefs.get? "State::add") = some .and := by
  simp only [replaced,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert_self]
  kernel_rfl

private theorem reject {s t : St} (ok : Calls.passes.run s = .ok ((),t))
    (orig : firstTest (t.fnDefs.get? "State::add") = some .eq) :
    Calls.passes.run s ≠ .ok ((),replaced t) := by
  intro h
  have same := congrArg (fun x => firstTest (x.2.fnDefs.get? "State::add"))
    (Except.ok.inj (ok.symm.trans h))
  have bad := orig.symm.trans (same.trans (changed t))
  cases Option.some.inj bad

private theorem signatures {s : St} (a : Calls.Exact (Calls.schema witness) (Fields.ids book)
    ownerId (items.flatMap headers) s) :
    (replaced s).callables = s.callables ∧
    s.callables.get? "State::add" = s.callables.get? "State::update" ∧
    (s.callables.get? "State::add").isSome = true ∧
    firstTest (s.fnDefs.get? "State::add") = some .eq := by
  obtain ⟨sigA,fnA⟩ := a "State::add"
  have sigB := (a "State::update").1
  exact ⟨rfl,sigA.trans (Eq.trans (by kernel_rfl) sigB.symm),
    (congrArg Option.isSome sigA).trans (by kernel_rfl),
    (congrArg firstTest fnA).trans (by kernel_rfl)⟩

theorem rejectBody :
    (replaced declared).callables = declared.callables ∧
    declared.callables.get? "State::add" = declared.callables.get? "State::update" ∧
    (declared.callables.get? "State::add").isSome = true ∧
    firstTest (declared.fnDefs.get? "State::add") = some .eq ∧
    firstTest ((replaced declared).fnDefs.get? "State::add") = some .and ∧
    Calls.passes.run populated ≠ .ok ((),replaced declared) := by
  obtain ⟨same,eq,yes,orig⟩ := signatures assigned.built.exact
  exact ⟨same,eq,yes,orig,changed declared,reject assigned.built.run orig⟩

#print axioms rejectBody
run_cmd Induction.audit ``rejectBody
end F0029.Instance.Case

