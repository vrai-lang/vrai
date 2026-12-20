import InstanceTargets
import InstanceValues

/- Re-establish both subcomputations of defineConsts in its actual input
state. No writes from another constant have been applied yet. -/
namespace F0029.Instance.Calls
open _root_.Surface _root_.Surface.Check
set_option maxHeartbeats 1800000
set_option Elab.async false

variable {g : Graph} {name : String} {w : Witness g name} {f : SourceFile}
  {m : ModelItem} {us : Array SrcUnit} {b : Names.Book} {rs : List Constants.Row}
  {st last : St} {id : Nat} {fs : List Check.Field}

theorem Assigned.live (a : Assigned w f m us b rs st id fs last)
    {v : Literal.Entry} (hv : v ∈ Literal.slots rs)
    (before : Literal.Agrees w (Literal.state g f m us b rs) v) :
    Literal.Agrees w last v := by
  have fresh : Literal.Fresh last v.key v.pos := by
    have root : last.units[0]!.pre = "" := by
      rw [a.built.frame]
      exact a.defined.scope.root
    refine ⟨?_,root,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals rw [a.built.frame,a.defined.frame]
    all_goals first | rfl | simp [Fields.before,Constants.view,Names.Book.view,start,Family.start]
  have hit : last.consts.get? v.key = some v.decl := by
    rw [a.built.frame,a.defined.frame]
    exact before.lookup
  exact Literal.agreeAt hv fresh hit before.source

run_cmd Induction.audit ``Assigned.live
end F0029.Instance.Calls
