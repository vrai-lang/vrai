import B0SemLoad

/-! Unconditional witness of the frozen, ordinary-acceptance-relative B0
    contract. The independent source interpreter needs no checker premise. -/
namespace F0029.B0
open Surface
set_option Elab.async false

set_option maxHeartbeats 1200000 in
theorem source_agrees {g m q} (spec : SpecB0 g m q) (bound : Within language q) :
    SourceAgrees g m q := by
  rcases q with ⟨s,p⟩
  have selection := source_frame spec bound
  dsimp only at selection
  obtain ⟨bs,xs,ps,qs,ini,nxt,pairs,sf,_,_,eq,frame,bi,init,bn,step,links⟩ := selection
  subst p
  obtain ⟨_,hd,_⟩ := spec.1
  have d := declared hd
  have types : ∀ f ∈ s.record.fields, namedType "Bool" f.ty = true := d.types
  have distinct : (s.fs.map Ident.text).Nodup := by
    simpa only [Source.fs,List.map_map,Function.comp_def] using
      of_decide_eq_true (Bool.and_eq_true_iff.mp d.fields).2
  obtain ⟨steps,preds⟩ := inspection_room bound
  let fr := semFrame s ini nxt pairs sf
  let ctx : SourceSem.Ctx := ⟨fr,[]⟩
  have state : ctx.frame.state = s.record := rfl
  have start := source_action bi init state types bs none (by
    intro i e read
    obtain ⟨_,rfl⟩ := initial_read read
    rw [SourceSem.eval]; rfl)
  refine ⟨ctx,source_load frame types start,d.path,rfl,links.refs,links.decls,?_⟩
  intro σ
  constructor
  · apply source_action bn step state types (fun i => eval σ (xs i))
      (some (recordValue s.fs s.record.name.text σ))
    intro i e read
    have enough : (xs i).depth 2 ≤ 509 := Nat.le_trans (steps i) (by decide)
    exact (live_read read).source_eval (ctx := ctx) rfl distinct σ s.record.name.text enough
  · rw [SourceSem.preds,no_generated ctx.frame types]
    exact source_observations links.bodies state distinct preds σ

theorem source_evaluation : SourceEvaluation := fun _ _ _ _ => source_agrees

theorem language_guarantee : LanguageGuarantee elaborate :=
  guarantee_of_evaluations core_evaluation source_evaluation

run_cmd Induction.audit ``source_agrees
run_cmd Induction.audit ``source_evaluation
run_cmd Induction.audit ``language_guarantee
#print axioms source_agrees
#print axioms source_evaluation
#print axioms language_guarantee

end F0029.B0
