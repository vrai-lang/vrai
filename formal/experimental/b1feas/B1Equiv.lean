import B1Choice

namespace B1Feas
open Pipeline Pipeline.Lowering TypedTLA

-- Only the operational fields covered by modelEq. In particular this
-- observes every slot, even after a false predicate. No event positions.
structure Obs where
  cfg : Cfg
  deadlock : Bool
  assumes : List EvalRes
  initial : List Val × Bool
  successors : List Val × Bool
  invs : List EvalRes
  constraints : List EvalRes
  stepConstraints : List EvalRes
  stepProps : List EvalRes
  terminal : Option EvalRes

def observe (m : Model) (s t : Val) : Obs :=
  let ρ := Model.env s
  let σ := Model.env2 s t
  let empty : ValEnv := fun _ => none
  ⟨m.cfg,m.deadlock,m.assumes.map (evalM m.cfg .empty empty),m.evA empty m.init,m.evA ρ m.next,
   m.invs.map (evalM m.cfg .empty ρ),m.constraints.map (evalM m.cfg .empty ρ),m.stepConstraints.map (evalM m.cfg .empty σ),
   m.stepProps.map (evalM m.cfg .empty σ),m.terminal.map (evalM m.cfg .empty ρ)⟩

def ModelEquiv (l e : Model) : Prop := ∀ s t, observe l s t = observe e s t

theorem values {c D ρ} (hd : Defined D ρ) :
    ∀ {l e}, eqEs c D l e = true →
      l.map (evalM c .empty ρ) = e.map (evalM c .empty ρ)
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    simp only [eqEs,Bool.and_eq_true] at h
    simp only [List.map_cons,eqE_sound h.1 (agree_nil ρ hd),values hd h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [eqEs] at h

theorem modelEq_equiv {L E : Model} (h : modelEq L E = true) : ModelEquiv L E := by
  simp only [modelEq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc,hd⟩,ha⟩,hi⟩,hn⟩,hv⟩,hs⟩,hc'⟩,hp⟩,ht⟩ := h
  intro s t
  have nil : Defined [] (fun _ => none) := by simp [Defined]
  have term : L.terminal.map (evalM L.cfg .empty (Model.env s)) =
      E.terminal.map (evalM L.cfg .empty (Model.env s)) := by
    revert ht
    cases L.terminal <;> cases E.terminal <;> simp [eqOpt]
    intro h
    exact eqE_sound h (agree_nil _ (env_defined s))
  simp only [observe,Model.evA,← hc,hd,values nil ha,Alias.aeqRight_sound hi nil,
    Alias.aeqRight_sound hn (env_defined s),values (env_defined s) hv,
    values (env_defined s) hs,values (env2_defined s t) hc',values (env2_defined s t) hp,term]

def norm (n : Nat) (m : Model) : Model :=
  {m with init := action n [] m.init, next := action n stateVars m.next,
          invs := m.invs.map (scalar stateVars)}

theorem norm_equiv (n : Nat) (m : Model) : ModelEquiv (norm n m) m := by
  intro s t
  have nil : Defined [] (fun _ => none) := by simp [Defined]
  have inv : evalM m.cfg .empty (Model.env s) ∘ scalar stateVars =
      evalM m.cfg .empty (Model.env s) := funext fun e => scalar_eval _ e (env_defined s)
  simp only [observe,norm,Model.evA,action_eval _ _ _ nil,
    action_eval _ _ _ (env_defined s),List.map_map,inv]

theorem norm_safe (n : Nat) (m : Model) : SafeC (norm n m) ↔ SafeC m := by
  have init : (norm n m).evA (fun _ => none) (norm n m).init =
      m.evA (fun _ => none) m.init := action_eval _ _ _ (by simp [Defined])
  have nextA (s) : (norm n m).evA (Model.env s) (norm n m).next =
      m.evA (Model.env s) m.next := action_eval _ _ _ (env_defined s)
  have i : (norm n m).Init = m.Init := funext fun s => by simp only [Model.Init,init]
  have j : (norm n m).Next = m.Next := funext fun s => funext fun t => by
    simp only [Model.Next,nextA]
  have same (ρ) (es) : (norm n m).allOf ρ es = m.allOf ρ es := by
    induction es with
    | nil => rfl
    | cons e es ih => simp only [Model.allOf,ih,Model.ev]; rfl
  have states (s) : (norm n m).stateIn s = m.stateIn s := same _ m.constraints
  have steps (s t) : (norm n m).stepIn s t = m.stepIn s t := same _ m.stepConstraints
  have edge (s t) : (norm n m).inModel s t = m.inModel s t := by
    simp only [Model.inModel,states,steps]
  have ic : (norm n m).InitC = m.InitC := funext fun s => by simp only [Model.InitC,i,states]
  have jc : (norm n m).NextC = m.NextC := funext fun s => funext fun t => by
    simp only [Model.NextC,j,edge]
  have holds (s) : (norm n m).Holds s ↔ m.Holds s := by
    simp only [Model.Holds,norm,List.forall_mem_map,Model.ev,scalar_eval _ _ (env_defined s)]
  simp only [SafeC,Model.GlobalC,Model.Global,Model.InitOk,Model.LocalC,Model.Quiet,
    Model.StepOk,ic,jc,i,j,init,nextA,holds,states,edge]
  exact Iff.rfl

def compareIR (ir : SpockIR.Ctx) (e : Model) (n : Nat) : Bool :=
  CertifiedRun.continuationFree ir.prog &&
  match mkCx ir with
  | none => false
  | some c => match liftModel c liftFuel with
    | none => false
    | some l => modelEq (norm n l) (norm n e)

theorem comparison {ir e n} (h : compareIR ir e n = true) :
    CertifiedRun.continuationFree ir.prog = true ∧
    (∃ c l, mkCx ir = some c ∧ liftModel c liftFuel = some l ∧
      ModelEquiv l e ∧ (SafeC l ↔ SafeC e)) ∧ (IRSafe ir → SafeC e) := by
  obtain ⟨order,ok⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨order,?_⟩
  split at ok
  · contradiction
  next c cx =>
    split at ok
    · contradiction
    next l lift =>
      have equiv : ModelEquiv l e := fun s t =>
        (norm_equiv n l s t).symm.trans ((modelEq_equiv ok s t).trans (norm_equiv n e s t))
      have safe := (norm_safe n l).symm.trans ((safeC_iff ok).trans (norm_safe n e))
      refine ⟨⟨c,l,cx,lift,equiv,safe⟩,?_⟩
      have props : c.c = ir ∧ c.recs = [] := by
        unfold mkCx at cx
        split at cx <;> cases cx
        exact ⟨rfl,rfl⟩
      intro hS
      rw [← props.1] at hS
      exact safe.mp (lifted_safe props.2 lift hS)

#print axioms comparison
end B1Feas
