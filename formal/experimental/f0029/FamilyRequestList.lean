import FamilyPredicateEntry
import Pipeline.Surface.Tr.Full

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr

/-- The two production traversals must consume the same ordered references.
Each occurrence contributes its own translation and resolved name. -/
structure RequestList (s : Check.St) (S : TypedTLA.Ty) (rs : List Frame.Ref)
    (ts : List (Tm .empty (Pipeline.Model.selfTy S) .bool)) : Prop where
  terms : (rs.map Frame.Ref.expr).mapM (statePred s S) = .ok ts
  names : (rs.map Frame.Ref.expr).mapM (refName s) = .ok (rs.map (·.member.text))

variable {s : Check.St} {S : TypedTLA.Ty}

theorem RequestList.nil : RequestList s S [] [] := ⟨rfl,rfl⟩

theorem RequestList.cons {r : Frame.Ref} {rs t ts f k}
    (found : refFn s r.expr = .ok (f,0,k)) (name : f.name.text = r.member.text)
    (pred : statePred s S r.expr = .ok t)
    (rest : RequestList s S rs ts) : RequestList s S (r :: rs) (t :: ts) := by
  have named : refName s r.expr = .ok r.member.text := by
    rw [refName,found,← name]
    rfl
  constructor
  · rw [List.map_cons,List.mapM_cons,pred,rest.terms]
    rfl
  · rw [List.map_cons,List.mapM_cons,named,rest.names]
    rfl

run_cmd Induction.audit ``RequestList.nil
run_cmd Induction.audit ``RequestList.cons
end F0029.Family.Decl
