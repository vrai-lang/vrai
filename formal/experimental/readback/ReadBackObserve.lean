import ReadBackInventory

namespace F0029.RustSearch.ReadBack
open Pipeline Pipeline.Lowering SpockIR

/-- A successful IR collection preserves every yield, in order, with no
    interleaved errors or limits. No such inversion is claimed for errors. -/
theorem ordered {os : Outs} {xs : List Val} (h : collect os = .ok xs) :
    os = xs.map (fun x => some (.ok () x)) := by
  induction os generalizing xs with
  | nil => cases h; rfl
  | cons o os ih =>
    match o with
    | none | some (.err ..) => cases h
    | some (.ok () x) =>
      cases he : collect os with
      | error => rw [collect,he] at h; cases h
      | ok vs => rw [collect,he] at h; cases h; exact congrArg (_ :: ·) (ih he)

/-- Observational limit. Moving a fault across a yield is invisible to
    the two full-run summaries but visible to a short-circuit observer.
    This example uses abstract outcomes. -/
theorem orderLoss (v : SourceSem.Val) (x : Val) (e : Err) :
    let ok := SourceSem.Run.done [v] false
    let fault := SourceSem.Run.done [] true
    let yieldFirst : Outs := [some (.ok () x),some (.err e x)]
    let faultFirst : Outs := yieldFirst.reverse
    ok.join fault = fault.join ok ∧
    collect yieldFirst = .error e ∧ collect faultFirst = .error e ∧
    firstOk yieldFirst = .ok true ∧ firstOk faultFirst = .error e := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

variable {p : Packet}

/-- The original, admitted context, the checker on its projection, and
    the actual production translation. The latter has its own model. -/
structure Views (p : Packet) where
  a : Admission p
  e : Keyed.Evidence p.graph p.id.model
  prod : Pipeline.Model

namespace Views
variable (d : Views p)

def pairs := (raw p.answer).zip (d.a.initial :: d.a.more)

/-- The initialization judgment includes the original action, before
    deduplication. Admission already fixes the IR start and source load. -/
abbrev Init : Prop :=
  row p d.a.layout d.a.tags d.a.first = some d.a.initial ∧
  SourceSem.runBody d.a.ctx none d.a.ctx.frame.init = .done [d.a.initial] false ∧
  d.e.core.model.evA (fun _ => none) d.e.core.model.init = ([bk p.program d.a.first],false) ∧
  d.prod.evA (fun _ => none) d.prod.init = ([bk p.program d.a.first],false)

/-- Successors are proposed by the IR evaluator. Any error (including
    failure to convert a row) must fail an independent equality below. -/
def outputs (x : Val) := (d.a.ir.successors x).toOption.getD []
def images (x : Val) :=
  (readRows p d.a.layout d.a.tags (d.outputs x)).getD []

abbrev Next (m : Pipeline.Model) (x : Val) (us : List Val) (b : Bool) : Prop :=
  m.stateIn (bk p.program x) = some true ∧
  (∀ u ∈ us, m.inModel (bk p.program x) (bk p.program u) = some true) ∧
  m.evA (Model.env (bk p.program x)) m.next = (coreRows p.program us,false) ∧
  m.invs.map (m.ev (Model.env (bk p.program x))) = [.ok (.bool b)]

abbrev Compare (x : Val) (y : SourceSem.Val) (us : List Val) (vs : List SourceSem.Val)
    (b : Bool) : Prop :=
  @decide _ (CertifiedRun.rangeD d.a.ir (stateTy d.a.ir.prog) x) = true ∧
  row p d.a.layout d.a.tags x = some y ∧
  (d.a.ir.successors x).toOption = some us ∧
  readRows p d.a.layout d.a.tags us = some vs ∧
  SourceSem.step d.a.ctx y = .done vs false ∧
  SourceSem.successors d.a.ctx y = vs ∧
  us.Nodup ∧ vs.Nodup ∧ (coreRows p.program us).Nodup ∧
  (d.a.ir.stateIn x).toOption = some true ∧
  (∀ u ∈ us, (d.a.ir.inModel x u).toOption = some true) ∧
  d.a.ir.prog.model.invariants.map (fun f => (d.a.ir.predicate f x).toOption) = [some b] ∧
  SourceSem.preds d.a.ctx y = [.verdict (if b then .holds else .fails)] ∧
  SourceSem.diagnose d.a.ctx y = .ok (if b then none else some (.predicateFalse 0)) ∧
  SourceSem.engineDiagnose d.a.ctx y = .ok (if b then none else some (.predicateFalse 0)) ∧
  Next (p := p) d.e.core.model x us b ∧ Next (p := p) d.prod x us b

abbrev AtRow (x : Val) (y : SourceSem.Val) (b : Bool) : Prop :=
  d.Compare x y (d.outputs x) (d.images x) b

def check (x : Val) (y : SourceSem.Val) (b : Bool) : Bool :=
  decide (d.AtRow x y b)

theorem check_iff {x y b} : d.check x y b = true ↔ d.AtRow x y b :=
  decide_eq_true_iff

private theorem ok {r : M α} (h : r.toOption = some x) : r = .ok x := by
  cases r with
  | ok => cases h; rfl
  | error => cases h

theorem initial (h : d.Init) :
    d.a.ir.initStates = .ok [d.a.first] ∧
    outs (actionProg d.a.ir maxDepth d.a.ir.prog.model.init []) =
      [some (.ok () d.a.first)] ∧
    d.e.core.source.initial = ([bk p.program d.a.first],false) := by
  exact ⟨d.a.startsIR, ordered d.a.startsIR, d.e.core.initial.symm.trans h.2.2.1⟩

/-- Invert the executable checks. In particular, no fallback in outputs
    or images can turn a fault into an empty choice. -/
theorem unpack {x y b} (h : d.AtRow x y b) :
    let us := d.outputs x
    let vs := d.images x
    let v := bk p.program x
    InTy d.a.ir (stateTy d.a.ir.prog) x ∧
    d.a.ir.successors x = .ok us ∧
    outs (actionProg d.a.ir maxDepth d.a.ir.prog.model.next [x]) =
      us.map (fun u => some (.ok () u)) ∧
    d.a.ir.stateIn x = .ok true ∧ (∀ u ∈ us, d.a.ir.inModel x u = .ok true) ∧
    (∃ f, d.a.ir.prog.model.invariants = [f] ∧ d.a.ir.predicate f x = .ok b) ∧
    SourceSem.successors d.a.ctx y = vs ∧
    d.e.core.source.successors v = (coreRows p.program us,false) ∧
    d.e.core.source.observations v = [.ok (.bool b)] ∧
    d.e.core.model.Next v = (fun w => w ∈ coreRows p.program us) ∧
    d.prod.Next v = (fun w => w ∈ coreRows p.program us) := by
  obtain ⟨ty,_,run,_,_,succ,_,_,_,st,steps,tests,_,_,_,pr,prod⟩ := h
  letI := CertifiedRun.rangeD d.a.ir (stateTy d.a.ir.prog) x
  have r := ok run
  refine ⟨of_decide_eq_true ty,r,ordered r,ok st,fun u hu => ok (steps u hu),?_,succ,
    (d.e.core.successors _).symm.trans pr.2.2.1, (d.e.core.observations _).symm.trans pr.2.2.2,
    ?_,?_⟩
  · cases hf : d.a.ir.prog.model.invariants with
    | nil => rw [hf] at tests; contradiction
    | cons f fs =>
      rw [hf,List.map_cons,List.cons.injEq,List.map_eq_nil_iff] at tests
      exact ⟨f, by rw [tests.2], ok tests.1⟩
  · funext w; unfold Model.Next; rw [pr.2.2.1]
  · funext w; unfold Model.Next; rw [prod.2.2.1]

end Views
end F0029.RustSearch.ReadBack
