import ProductionPlan

namespace B1.V1.Production
open Surface F0029 Receiver SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ : State (columns h.state)}
  {p : Machine.Program} {last : Machine.Layout} {ts : List Machine.Term}

open Strict

theorem gather {α} {P : α → Type} {xs : List α}
    (all : ∀ x ∈ xs, Nonempty (P x)) : Nonempty (Machine.Evidence P xs) := by
  induction xs with
  | nil => exact ⟨.nil⟩
  | cons x xs ih =>
    obtain ⟨head⟩ := all x List.mem_cons_self
    obtain ⟨tail⟩ := ih (fun y m => all y (List.mem_cons_of_mem x m))
    exact ⟨.cons head tail⟩

theorem global {a : Pass.Entry} {ctx prior code} (r : Pass.Recorded a)
    (d : Free.Compiled ctx prior a code) : Nonempty (Machine.Global (a.code code)) := by
  obtain ⟨_,vs,args⟩ := Pass.parameterWitness r.params
  have nd := (checked_helper r.lexical args).1
  have eq : a.params = vars vs := Option.some.inj (r.params.symm.trans args.formals)
  have aligned : InScope a.params (Machine.scope (fun _ => none) (formalHints a.params)) := by
    rw [eq]
    have scope := args.context nd (show InScope [] (fun _ => none) from by
      intro x b hit; contradiction)
    rwa [List.append_nil] at scope
  obtain ⟨ev,_⟩ := d.infer aligned Machine.Signatures.empty
  exact ⟨ev⟩

-- Start at a member of the actual final table. Recover the matching
-- declaration and its own earlier prefix, then identify its exact code.
theorem globalsTyped {xs} (src : Pass.Source g c h q xs) (room : Within q.cost)
    (d : LoadProof.Loaded g c h q u fr σ)
    (done : Pass.Finished (base h.state) xs (globals h.items) last) :
    Nonempty (Machine.Evidence Machine.Global last.functions) := by
  apply gather
  intro f mem
  have key : f.key ∈ xs.map Pass.Entry.key := by
    rw [← done.built.keys]; exact List.mem_map_of_mem mem
  obtain ⟨a,ma,name⟩ := List.mem_map.mp key
  obtain ⟨left,right,prior,eq,built,find⟩ := done.built.lookup src.unique ma
  obtain ⟨code,compiled⟩ := Free.entries src room d.ready _ left a right prior eq built
  have unique : (last.functions.map Machine.Function.key).Nodup := done.built.keys.symm ▸ src.unique
  rw [name,Pass.found Machine.Function.key unique mem,Leaf.resolved compiled.hit] at find
  rw [Option.some.inj find]
  exact global (src.ordered.mem ma) compiled

theorem methods {cs ctx ms prev fs} (seq : Methods.Sequence cs ctx last prev fs ms) :
    Nonempty (Machine.Evidence (Machine.Predicate (packed cs)) ((B0.roots ms).map Prod.snd)) := by
  induction seq with
  | nil => exact ⟨.nil⟩
  | cons d _ ih =>
    obtain ⟨head⟩ := d.meaning.typed
    obtain ⟨tail⟩ := ih
    exact ⟨.cons head tail⟩

theorem namedTyped (order : Order h q u fr p ts) :
    Nonempty (Machine.Evidence (Machine.Predicate (packed (columns h.state))) ts) := by
  apply gather
  intro t mem
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem mem
  have lt : i < fr.requests.length := order.length ▸ hi
  obtain ⟨o,f,hit⟩ : ∃ o f, fr.requests[i]? = some (o,f) := ⟨_,_,List.getElem?_eq_getElem lt⟩
  obtain ⟨_,_,_,_,_,_,_,_,pos,_,meaning⟩ := order.position hit
  rw [List.getElem?_eq_getElem hi,eq] at pos
  rw [Option.some.inj pos]
  exact meaning.typed

end B1.V1.Production
