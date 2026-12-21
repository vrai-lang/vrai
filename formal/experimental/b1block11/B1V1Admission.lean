import B1V1Binding
import ProductionStart

namespace B1.V1.Scheduled
open Surface F0029

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}

structure Admission (g : Graph) (c : Scope.Invocation) where
  header : Header
  candidate : Candidate
  spec : Formed g c header candidate
  room : Within candidate.cost
  bound : Bound g c candidate.reading.layout
  core : Machine.Checked g c.model
  produced : Machine.produce g c.model = some core
  ready : Finite.ready core = true
  enabled : core.model.deadlock = true
  crossed : cross g c candidate.reading.layout = true
  agreement : Agreement g c.model candidate.reading.layout

def Admission.layout (a : Admission g c) := a.candidate.reading.layout

theorem produce (s : Formed g c h q) (room : Within q.cost) :
    ∃ k, Machine.produce g c.model = some k ∧ Finite.ready k = true ∧
      k.model.deadlock = true ∧ cross g c q.reading.layout = true ∧
      Agreement g c.model q.reading.layout := by
  obtain ⟨k,eq,ready,_,_,_,_,_,plan,_,facts,_⟩ := Production.starts s room
  exact ⟨k,eq,ready,facts.enabled,plan.crossed s room⟩

-- The executable path retrieves the original header and producer output.
-- Their existence, readiness and binding follow from classification alone.
def select (ok : classify g c = some q) : Admission g c :=
  let spec := classify_iff.mp ok
  let h := (header g c).get (by obtain ⟨_,s⟩ := spec.1; rw [s.original]; rfl)
  have formed : Formed g c h q := by
    obtain ⟨x,s⟩ := spec.1
    have eq : x = h := Option.some.inj (s.original.symm.trans (Option.some_get _).symm)
    exact eq ▸ s
  have existsCore := produce formed spec.2
  let k := (Machine.produce g c.model).get (by obtain ⟨_,e,_⟩ := existsCore; rw [e]; rfl)
  have eq : Machine.produce g c.model = some k := (Option.some_get _).symm
  have facts : Finite.ready k = true ∧ k.model.deadlock = true ∧
      cross g c q.reading.layout = true ∧ Agreement g c.model q.reading.layout := by
    obtain ⟨_,hit,rest⟩ := existsCore
    rw [Option.some.inj (eq.symm.trans hit)]
    exact rest
  ⟨h,q,formed,spec.2,by unfold Bound; rw [ok]; rfl,k,eq,
    facts.1,facts.2.1,facts.2.2.1,facts.2.2.2⟩

def admit (g : Graph) (c : Scope.Invocation) : Option (Admission g c) :=
  match hit : classify g c with
  | none => none
  | some _ => some (select hit)

theorem admitted : (admit g c).isSome = (classify g c).isSome := by
  unfold admit; split <;> simp_all

theorem Admission.unique (a b : Admission g c) :
    a.header = b.header ∧ a.layout = b.layout ∧ a.core = b.core :=
  ⟨Option.some.inj (a.spec.original.symm.trans b.spec.original),
   (a.bound.unique b.bound).1,Option.some.inj (a.produced.symm.trans b.produced)⟩

end B1.V1.Scheduled
