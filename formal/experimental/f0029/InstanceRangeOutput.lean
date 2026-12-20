import InstanceRangeCase
import Pipeline.Surface.Tr.Reading

/- Re-check the supplied certificate on a quotation of the production output.
Quotation and the link to Tr.accept are executable observations here. The kernel
checks the literal output and the certificate, without trusting the quotation
as a proof that production translation returned this particular model. -/
namespace F0029.Finite.Run
open Pipeline Pipeline.Surface TypedTLA
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
set_option Elab.async false

deriving instance Lean.ToExpr for ArithMode
deriving instance Lean.ToExpr for BvArithOp
deriving instance Lean.ToExpr for BvBitOp
deriving instance Lean.ToExpr for TypedTLA.Expr
deriving instance Lean.ToExpr for Action
deriving instance Lean.ToExpr for Fair
deriving instance Lean.ToExpr for IntMode
deriving instance Lean.ToExpr for Cfg
deriving instance Lean.ToExpr for Model

elab "productionModel%" : term => do
  let .ok t := Tr.accept graph selection | throwError "production translation refused"
  return Lean.toExpr t.meaning.model

def quoted : Model := productionModel%

def exactOutput : Bool := Id.run do
  let .ok t := Tr.accept graph selection | return false
  let h := checked.source.frame.header
  return decide (t.meaning.model = quoted) && t.state == Instance.Case.witness.owner &&
    t.invNames == typesName :: h.invs.map (·.member.text) && quoted.deadlock == h.deadlock &&
    quoted.invs.length == t.invNames.length && quoted.assumes.isEmpty &&
    t.propErrs.isEmpty && t.ignored.isEmpty && !t.assumptionsOnly

#guard exactOutput

def rechecks (m : Model) : Candidate → Prop
  | .closure t => checkTree m t = true ∧ Safe m ∧ checkTree m (Tree.ofList t.toList.tail) = false
  | .failure .stepFault [v] =>
    IsTrace m [v] ∧ m.assumes = [] ∧ (m.evA (fun _ => none) m.init).2 = false ∧
    m.invs.all (fun i => isTrue (m.ev (Model.env v) i)) = true ∧
    (m.evA (Model.env v) m.next).2 = true ∧ replayErr m [v] = true ∧ ¬ Safe m
  | _ => False

def checkOutput (m : Model) : Candidate → Bool
  | .closure t => checkTree m t && !checkTree m (Tree.ofList t.toList.tail)
  | .failure .stepFault [v] =>
    isTraceB m [v] && m.assumes.isEmpty && !(m.evA (fun _ => none) m.init).2 &&
    m.invs.all (fun i => isTrue (m.ev (Model.env v) i)) &&
    (m.evA (Model.env v) m.next).2 && replayErr m [v]
  | _ => false

theorem sound {m : Model} {c : Candidate} (ok : checkOutput m c = true) : rechecks m c := by
  unfold checkOutput at ok
  split at ok
  · simp only [Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨ok.1,checkTree_sound _ _ ok.1,ok.2⟩
  · simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_iff] at ok
    obtain ⟨⟨⟨⟨⟨path,empty⟩,init⟩,invs⟩,step⟩,error⟩ := ok
    exact ⟨isTraceB_sound path,empty,init,invs,step,error,
      replay_refutes (tr := _) (.inr (.inl error))⟩
  · contradiction

theorem rechecked : quoted.plain = true ∧ quoted.cfg.ints = .checked64 ∧ rechecks quoted claim :=
  ⟨by kernel_rfl,by kernel_rfl,sound (by decide +kernel)⟩

def states : List Val := match claim with
  | .closure t => t.toList
  | .failure _ tr => tr

/-- Compare the actual ordered results, including duplicate successors, faults
and the generated test. The quantifier covers just this packet's states. -/
theorem onPacket :
    quoted.deadlock = checked.source.frame.header.deadlock ∧
    quoted.assumes.map (quoted.ev (fun _ => none)) = checked.source.assumptions ∧
    quoted.evA (fun _ => none) quoted.init = checked.source.initial ∧
    ∀ v ∈ states, quoted.evA (Model.env v) quoted.next = checked.source.successors v ∧
      quoted.invs.map (quoted.ev (Model.env v)) = checked.source.observations v := by
  refine ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,?_⟩
  have step : states.map (fun v => quoted.evA (Model.env v) quoted.next) =
      states.map checked.source.successors := by kernel_rfl
  have inv : states.map (fun v => quoted.invs.map (quoted.ev (Model.env v))) =
      states.map checked.source.observations := by kernel_rfl
  exact fun v h => ⟨List.map_inj_left.mp step v h,List.map_inj_left.mp inv v h⟩

#print axioms onPacket
run_cmd Induction.audit ``onPacket
#print axioms rechecked
run_cmd Induction.audit ``rechecked
end F0029.Finite.Run
