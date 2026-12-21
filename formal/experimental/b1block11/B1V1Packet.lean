import B1V1Answer

namespace B1.V1.Scheduled
open F0029 RustSearch

-- The typed answer has exactly one row list. A closure has no trace or
-- failure origin. Only a named invariant can carry a failure trace.
def AnswerAgrees (p : Packet) (a : Admission p.graph p.call) (ir : SpockIR.Ctx)
    (answer : Answer) : Report → Prop
  | .invariant t => ∃ xs ss, answer = .invariant t.name xs ∧ AnswerProof p a ir t xs ss
  | .closure n => ∃ xs, answer = .closure xs ∧ n = p.distinct ∧ Cover.Evidence a p.program ir xs n

def rowsAt (p : Packet) (xs : List SpockIR.Val) : Report → Prop
  | .invariant t => p.answer = .invariant t.name xs
  | .closure n => p.answer = .closure xs ∧ n = p.distinct

def assess (p : Packet) (a : Admission p.graph p.call) (ir : SpockIR.Ctx)
    (load : SpockIR.Ctx.load p.program = .ok ir) :
    (ans : Answer) → Except String {t : Report // AnswerAgrees p a ir ans t}
  | .closure xs => do
    let ⟨ok⟩ ← requireFact "cover shape, comparison or closure"
      (Cover.check a ir xs p.distinct = true)
    return ⟨.closure p.distinct,xs,rfl,rfl,Cover.checked load ok⟩
  | .invariant name xs => do
    let ⟨typed⟩ ← requireFact "empty or ill-typed trace"
      (xs ≠ [] ∧ xs.all (Pipeline.Lowering.vtB p.program
        (Pipeline.Lowering.stateTy p.program)) = true)
    let some (.invariant i slot owner member) := (traceOf p xs).head?.bind (Finite.diagnose a.core)
      | throw "no final invariant failure"
    let ⟨r,hit⟩ ← checkedSome "unknown occurrence" a.layout.sites[i]?
    let ⟨location⟩ ← requireFact "wrong request or physical slot"
      (name = owner ++ "::" ++ member ∧ slot = r.physical ∧
       name = String.intercalate "::" r.written.key ∧ p.requests[i]?.map Request.name = some name)
    let ⟨names⟩ ← requireFact "source slot mismatch"
      (SourceSem.namesSlot p.graph p.id.model (.predicateFalse slot) (.request i) = true)
    let ⟨aligned⟩ ← requireFact "scalar row alignment" (RowAdapter.aligned a.header ir.prog xs = true)
    let ⟨ok⟩ ← requireFact "comparison or four-way replay" (check a ir xs i = true)
    return ⟨.invariant ⟨name,i,slot,xs.length⟩,by
      obtain ⟨ss,h⟩ := attach load hit location.2 typed names aligned ok
      exact ⟨xs,ss,rfl,h⟩⟩

structure Components (expected : CertifiedRun.Identity) (e : Retained) (p : Packet)
    (l : Layout) (t : Report) : Prop where
  observed : observation expected e p = true
  order : CertifiedRun.continuationFree p.program = true
  linked : ∃ (a : Admission p.graph p.call) (ir : SpockIR.Ctx), a.layout = l ∧
    inventory e p a.header l = true ∧ SpockIR.Ctx.load p.program = .ok ir ∧
    AnswerAgrees p a ir p.answer t

-- The installation must supply the expected identity independently.
-- l is a proposed complete source layout and is recomputed here.
def components (expected : CertifiedRun.Identity) (e : Retained) (p : Packet) (l : Layout) :
    Except String {t : Report // Components expected e p l t} := do
  let ⟨order⟩ ← requireFact "nested action continuation (#608)"
    (CertifiedRun.continuationFree p.program = true)
  let ⟨obs⟩ ← requireFact "strict observation" (observation expected e p = true)
  let ⟨a,_⟩ ← checkedSome "scalar admission" (admit p.graph p.call)
  let ⟨eq⟩ ← requireFact "source layout" (a.layout = l)
  let ⟨inv⟩ ← requireFact "scalar inventory" (inventory e p a.header l = true)
  let ⟨ir,load⟩ ← checkedOk "IR load" (SpockIR.Ctx.load p.program)
  let ⟨t,answer⟩ ← assess p a ir load p.answer
  return ⟨t,obs,order,a,ir,eq,inv,load,answer⟩

structure Checked (expected : CertifiedRun.Identity) (e : Retained) (p : Packet)
    (l : Layout) (t : Report) : Prop extends Components expected e p l t where
  plain : Ordinary p.graph p.call

theorem Components.identity {expected e p l t} (h : Components expected e p l t) :
    e.schema = "vrai.rust-search/3" ∧ e.issuer = contract ∧ p.id = expected ∧
    p.id = p.observed.id ∧ AnswerStatus p := by
  have obs := h.observed
  simp only [observation,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc] at obs
  exact ⟨obs.1,obs.2.1,obs.2.2.1,obs.2.2.2.1,obs.2.2.2.2.1⟩

theorem Checked.source {expected e p l t} (h : Checked expected e p l t) :
    ∃ xs ss, rowsAt p xs t ∧ sourceRows p.program xs = some ss ∧
      Certifies e.issuer p.graph p.call l t ss := by
  have tag := h.toComponents.identity.2.1
  obtain ⟨a,ir,rfl,_,_,linked⟩ := h.linked
  rw [tag]
  cases t with
  | invariant t =>
    obtain ⟨xs,ss,answer,proof⟩ := linked
    exact ⟨xs,ss,answer,proof.mapped,proof.publicData h.plain⟩
  | closure n =>
    obtain ⟨xs,answer,count,proof⟩ := linked
    obtain ⟨ss,mapped,source⟩ := coverSource proof h.plain
    exact ⟨xs,ss,⟨answer,count⟩,mapped,source⟩

def validate (expected : CertifiedRun.Identity) (e : Retained) (p : Packet)
    (l : Layout) (proposed : Report) : Except String (PLift (Checked expected e p l proposed)) := do
  let ⟨t,h⟩ ← components expected e p l
  let ⟨eq⟩ ← requireFact "wrong report" (t = proposed)
  let ⟨_,plain⟩ ← checkedOk "ordinary checker"
    (Surface.Check.checkModel p.graph p.call.model false)
  return ⟨eq ▸ (⟨h,_,plain⟩ : Checked expected e p l t)⟩

#print axioms Components.identity
#print axioms Checked.source
#print axioms validate

end B1.V1.Scheduled
