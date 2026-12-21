import PredicateInline
import ActionExports

namespace B1.V1.Methods.Exports
open Surface F0029 Receiver Actions Actions.Exports SetupProof

-- Both original graphs, with the actual frame and load witnesses from
-- Block 9. The crossed source identity remains separately observable.
theorem complete (s : Sample) :
    cross (graph s) (cmd s) (candidate s).reading.layout = true ∧
    Agreement (graph s) (cmd s).model (candidate s).reading.layout ∧
    ∃ p, Inline (graph s) (cmd s) (original s) (candidate s) (context s) (input s) p := by
  obtain ⟨ok,bound⟩ := formed s
  obtain ⟨load,read,identity⟩ := frame s
  obtain ⟨cr,ag⟩ := crossing (g := graph s) (c := cmd s) (q := candidate s)
    ⟨⟨_,ok⟩,bound⟩ identity
  exact ⟨cr,ag,resolve ok bound load read⟩

-- Read the real program. There is no default on a failed resolution.
def output (s : Sample) : Machine.Program :=
  (Machine.resolveInline (original s).items (input s)).toOption.get (by
    obtain ⟨_,hit,_⟩ := (complete s).2.2
    rw [hit]; rfl)

theorem constructed (s : Sample) :
    Inline (graph s) (cmd s) (original s) (candidate s) (context s) (input s) (output s) := by
  obtain ⟨p,ok⟩ := (complete s).2.2
  have eq : output s = p := by
    unfold output
    apply Option.get_of_eq_some
    rw [ok.1]; rfl
  rw [eq]
  exact ok

theorem every (s : Sample) :
    let p := output s
    Nonempty (Machine.Evidence (Machine.Method p.state) p.methods) ∧
    p.methods.map Machine.Function.key = (predicates (original s)).map (·.name.text) ∧
    ∀ f ∈ predicates (original s), ∃ t,
      p.methods.find? (·.key == f.name.text) = some (entry f t) ∧
      p.predicates.lookup f.name.text = some t ∧ Meaning (cols s) (context s) f t := by
  obtain ⟨_,_,_,_,_,r⟩ := constructed s
  refine ⟨r.table.2.2.2,r.table.1,?_⟩
  intro f mem
  obtain ⟨_,_,t,_,d,found,lookup,_⟩ := r.lookup mem
  exact ⟨t,found,lookup,d.meaning⟩

end B1.V1.Methods.Exports
