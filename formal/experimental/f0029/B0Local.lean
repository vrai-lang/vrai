import B0TrActions

namespace F0029.B0
open Surface Surface.Check
set_option Elab.async false

open Pipeline.Surface Pipeline.Surface.Tr Rules
open TypedTLA (evalM evalActionM)

private theorem agree {q : Reading} {st : St} (parts : Parts q st)
    (init : evalActionM elabCfg (fun _ => none) parts.init.a = ([encode q.program.initial],false))
    (step : ∀ σ, evalActionM elabCfg (Pipeline.Model.env (encode σ)) parts.next.a =
      ([encode (advance q.program σ)],false))
    (preds : ∀ o ∈ q.program.requests, ∀ σ : State q.program.fields.length,
      evalM elabCfg .empty (Pipeline.Model.env (encode σ)) (parts.pred o.written).e =
        .ok (.bool (eval σ (q.program.predicates.get o.target).body))) :
    Agrees q.program parts.model.M := by
  refine ⟨init,fun σ => ⟨step σ,?_⟩⟩
  change (((q.program.requests.map Request.written).map parts.pred).map (·.e)).map
    (evalM elabCfg .empty (Pipeline.Model.env (encode σ))) = _
  simp only [observations,List.map_map,Function.comp_def]
  exact List.map_congr_left fun o mem => preds o mem σ

set_option maxHeartbeats 1000000 in
theorem local_translation : LocalTranslation := by
  intro g m q st plain spec bound checked recorded
  have entries := recorded.entries plain spec bound (observed plain spec bound checked)
  rcases q with ⟨s,p⟩
  obtain ⟨rs,_,h⟩ := spec.1
  change (program s rs).Yields p at h
  simp only [program] at h
  obtain ⟨_,hi,h⟩ := bind_iff.mp h
  obtain ⟨bs,init,h⟩ := bind_iff.mp h
  obtain ⟨_,hn,h⟩ := bind_iff.mp h
  obtain ⟨xs,step,h⟩ := bind_iff.mp h
  obtain ⟨ps,preds,h⟩ := bind_iff.mp h
  obtain ⟨qs,reqs,h⟩ := bind_iff.mp h
  cases pure_iff.mp h
  obtain ⟨stepRoom,predRoom⟩ := resolver_room bound
  have getInit : Available s st s.initial := entries _ (.head _)
  have getStep : Available s st s.step := entries _ (.tail _ (.head _))
  obtain ⟨first,start,linkedI,atI,evI⟩ := translate_action (Γ := fun _ => none)
    getInit hi init (fun i => .lit (bs i)) (by simp) (by
      intro i e read
      obtain ⟨_,rfl⟩ := initial_read read
      exact ⟨.lit,fun bad => (bad rfl).elim,by simp [Term.cost]⟩)
  obtain ⟨second,next,linkedN,atN,evN⟩ := translate_action
    (Γ := Pipeline.Model.selfTy (boolTuple s.fs.length)) getStep hn step xs (fun _ => rfl) (by
      intro i e read
      have fuel : (xs i).depth 1 ≤ 256 := stepRoom i
      have cost := (xs i).cost_bound
      exact ⟨live_read read,fun _ => rfl,Nat.le_trans cost (by omega)⟩)
  have allPreds (o) (mem : o ∈ qs) :
      statePred st (boolTuple s.fs.length) o.written.ref.expr =
        .ok (predicateAt st s.fs.length o.written) ∧
      ∀ σ : State s.fs.length, evalM elabCfg .empty (Pipeline.Model.env (encode σ))
        (predicateAt st s.fs.length o.written).e =
          .ok (.bool (eval σ (ps.get o.target).body)) := by
    have avail : Available s st o.written :=
      entries _ (.tail _ (.tail _ (List.mem_map_of_mem mem)))
    obtain ⟨_,hf,pr⟩ := (mapped preds).back _ (ps.get_mem o.target)
    exact translate_predicate avail (List.mem_filter.mp hf).1 pr
      ((written_requests (mapped reqs)).2 o mem) (predRoom _ (ps.get_mem o.target))
  let q : Reading := ⟨s,⟨s.fs,bs,xs,ps,qs⟩⟩
  have atPred : ∀ r ∈ writtenRefs q, statePred st (stateType q) r.ref.expr =
      .ok (predicateAt st s.fs.length r) := by
    intro r mem
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp mem
    exact (allPreds o ho).1
  let b : Parts q st := ⟨first,second,linkedI,linkedN,start,next,predicateAt st s.fs.length,
    atI,atN,atPred⟩
  exact ⟨b,agree b (evI bs _ (by simp)) (fun σ => evN σ _ (fun _ => rfl))
    (fun o mem => (allPreds o mem).2)⟩

theorem guarantee_of_evaluations (core : CoreEvaluation) (source : SourceEvaluation) :
    LanguageGuarantee elaborate :=
  guarantee_of_passes body_pass local_translation core source

run_cmd Induction.audit ``local_translation
run_cmd Induction.audit ``guarantee_of_evaluations
#print axioms local_translation
#print axioms guarantee_of_evaluations

/-- The production side of the contract, before either evaluation bridge.
    Readiness of the finite producer is deliberately absent here. -/
theorem production {g : Graph} {m : String} {q : Reading}
    (plain : Plain g m) (spec : SpecB0 g m q) (bound : Within language q) :
    ∃ a : Payload g m, Machine.produce g m = some a.checked ∧
      Check.checkModel g m true = .ok a.recorded ∧ Front.run g m = .ok a.recorded ∧
      Tr.trFull a.recorded = .ok a.full ∧ Tr.accept g m = .ok a.full ∧
      a.full.model.M.Typed a.full.model.S ∧ a.candidate = a.full.model.M ∧
      RetainsExactly q a ∧ Agrees q.program a.full.model.M := by
  obtain ⟨_,decls,h⟩ := spec.1
  obtain ⟨_,last,pass,a⟩ := body_pass g m q plain spec bound
  have check : checkModel g m true = .ok {last with effects := []} := by
    rw [(declared decls).checker_bodies plain h,pass]; rfl
  obtain ⟨b,ev⟩ := local_translation g m q _ plain spec bound check a
  obtain ⟨c,origin,requests⟩ := source_has_checked spec bound
  obtain ⟨front,tr,accept⟩ := a.accept plain spec bound b check
  exact ⟨payload c b,Machine.produce_complete c,check,front,tr,accept,b.model.ok,rfl,
    a.retains plain spec bound b origin requests,ev⟩

run_cmd Induction.audit ``production
#print axioms production

end F0029.B0
