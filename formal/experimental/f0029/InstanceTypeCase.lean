import InstanceDeclared
import InstanceReadCase

namespace F0029.Instance.Case
open _root_.Surface Names
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option Elab.async false

def initial := Instance.start subject.1 file model units
def book := (build initial {}).get (by kernel_rfl)

def allocation (b : Book) (d : Frame.Domain) : Option (Check.TypeDef × Nat) := do
  let i ← b.index d.name.text
  return (← b.types[i]?,← b.origins[i]?)

def required (d : Frame.Domain) : Option (Check.TypeDef × Nat) :=
  some (⟨d.name.text,.atoms (d.labels.map Ident.text)⟩,0)

theorem domains {b : Book} {ds : List Frame.Domain}
    (h : ds.map (allocation b) = ds.map required) :
    ∀ d ∈ ds, hasAtoms b d := by
  intro d mem
  have hit := List.map_inj_left.mp h d mem
  obtain ⟨i,idx,rest⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨t,ty,rem⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨u,origin,eq⟩ := Option.bind_eq_some_iff.mp rem
  cases Option.some.inj eq
  exact ⟨i,idx,ty,origin⟩

theorem types : Declared witness file model units book := by
  refine declared selection (by kernel_rfl) ?_ ?_
  · exact ⟨(book.index witness.owner).getD 0,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  · exact domains (by kernel_rfl)

#print axioms types
run_cmd Induction.audit ``types
end F0029.Instance.Case
