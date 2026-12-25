import Specialization
import CallableControls

/-! F0029's experimental provider receives the parsed graph and a
request. It never reads an allocation or a recording table. -/
namespace Independence.Provider
open Surface F0029.Raw.Provider

def answer (g : Graph) (args : List F0029.Value) (q : Instance) :=
  (provide (specialize g) q, Controls.execute (specialize g) q args)

def run (g : Graph) (args : List F0029.Value) (qs : List Instance) :=
  qs.map fun q => (q,answer g args q)

/-- Even the rest of the graph can change, provided the requested
declaration is still selected at the same location. Includes refusal. -/
theorem independent {g h : Graph} {q : Instance} {xs ys : List Instance}
    (source : q.toLocation.read g = q.toLocation.read h) (left : q ∈ xs) (right : q ∈ ys)
    (args : List F0029.Value) (result) :
    (q,result) ∈ run g args xs ↔ (q,result) ∈ run h args ys := by
  have same : specialize g q = specialize h q := by
    unfold specialize
    rw [source]
  have equal : answer g args q = answer h args q := by
    simp only [answer,Controls.execute,provide,prepare,same]
  simp only [run,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨_,_,rfl,rfl⟩; exact ⟨_,right,rfl,equal.symm⟩
  · rintro ⟨_,_,rfl,rfl⟩; exact ⟨_,left,rfl,equal⟩

end Independence.Provider
