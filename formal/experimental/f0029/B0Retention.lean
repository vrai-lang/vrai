import B0Claims

namespace F0029.B0
open Surface Pipeline.Surface
set_option Elab.async false

variable {g : Graph} {m : String} {q : Reading} {st : Check.St} {c : Machine.Checked g m}

theorem OriginAgreement.deadlock (h : OriginAgreement q c.source) (spec : SpecB0 g m q) :
    c.model.deadlock = false := by
  obtain ⟨_,decls,_⟩ := spec.1
  have d := declared decls
  obtain ⟨file,model,files,_,named,_,entries⟩ :=
    c.source.frame.single (by rw [d.files]; rfl)
  rw [d.files] at files
  cases List.singleton_inj.mp files
  have sel : Frame.named q.source.file.ast.items m = [q.source.model] := by
    have t := d.items
    generalize q.source.file.ast.items = items at t ⊢
    cases t <;> simp [Frame.named,d.selected]
  rw [sel] at named
  cases List.singleton_inj.mp named
  obtain ⟨_,_,_,_,_,_,_,_,_,_,e⟩ := d.settings
  rw [e,Frame.Input.entries,h.header.domains,h.header.given,h.header.closed] at entries
  change c.source.frame.header.deadlock = false
  unfold Frame.Input.deadlock
  cases ht : c.source.frame.header.tail <;>
    simp [ht,Frame.Assumptions.entries,Frame.Tail.entries,Frame.Slot.entry] at entries
  exact entries.2.2.2.2.1.1

theorem OriginAgreement.generated (h : OriginAgreement q c.source) :
    c.source.plan.generated = none := by
  obtain ⟨ms,a,b,eq,_⟩ := h.resolved
  rw [eq]; rfl

theorem OriginAgreement.count (h : OriginAgreement q c.source)
    (requests : RequestAgreement q c.source) :
    c.model.invs.length = q.program.requests.length := by
  have eq := congrArg List.length (c.observations (.bool false))
  simpa [Machine.Source.observations,Machine.Source.checks,h.generated,requests.count] using eq

theorem OriginAgreement.ready (h : OriginAgreement q c.source)
    (init : c.model.evA (fun _ => none) c.model.init = ([encode q.program.initial],false)) :
    Finite.ready c = true := by
  obtain ⟨ms,a,b,eq,_⟩ := h.resolved
  have load : c.load = .ready := by
    rw [c.load_eq,Machine.Source.load,Machine.Source.constants,Machine.Source.assumptions,eq,h.closed]
    rfl
  simp [Finite.ready,load,init]

def payload (c : Machine.Checked g m) (b : Parts q st) : Payload g m :=
  ⟨c,st,b.full,b.model.M⟩

theorem Recorded.retains (a : Recorded g q st) (plain : Plain g m) (spec : SpecB0 g m q)
    (bound : Within language q) (b : Parts q st) (origin : OriginAgreement q c.source)
    (requests : RequestAgreement q c.source) : RetainsExactly q (payload c b) := by
  have inputs := a.inputs plain spec bound b
  obtain ⟨_,decls,_⟩ := spec.1
  refine ⟨⟨B0.selection decls,a.selection⟩,⟨rfl,rfl,origin.layout⟩,⟨a.effects,a.wants,b.clean⟩,
    ⟨origin.header.init,origin.header.next,origin.deadlock spec⟩,?_,
    ⟨requests.refs,?_,?_⟩,⟨origin.generated,inputs.generated,requests.slot,origin.count requests⟩,
    ⟨_,inputs.claims,b.predicates,b.slots⟩⟩
  · intro r mem
    obtain ⟨f,hf,link⟩ := inputs.links _ mem
    exact ⟨f,hf,link.name,link.resolve⟩
  · rw [inventory_map q (fun r => r.ref.expr)]
    exact inputs.refs
  · rw [inventory_map q (fun r => r.member.text)]
    rfl

theorem Recorded.build (a : Recorded g q st) (plain : Plain g m) (spec : SpecB0 g m q)
    (bound : Within language q) (b : Parts q st) (origin : OriginAgreement q c.source)
    (requests : RequestAgreement q c.source) (run : Check.checkModel g m true = .ok st)
    (sem : Preserves q (payload c b)) : Built q (payload c b) := by
  obtain ⟨front,translated,accepted⟩ := a.accept plain spec bound b run
  exact ⟨plain,Machine.produce_complete c,origin.ready sem.core.1,run,front,translated,
    accepted,b.model.ok,rfl,a.retains plain spec bound b origin requests,sem⟩

run_cmd Induction.audit ``Recorded.retains
run_cmd Induction.audit ``Recorded.build
#print axioms Recorded.build
end F0029.B0
