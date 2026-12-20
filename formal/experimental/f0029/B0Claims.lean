import B0Assembly

namespace F0029.B0
open Surface Pipeline.Surface
set_option Elab.async false

variable {q : Reading} {st : Check.St} {b : Parts q st}

def Parts.claim (b : Parts q st) (r : Reference × Nat) : CertifiedRun.Claim :=
  ⟨r.1.qualified,0,r.1.path.lo,r.1.path.hi,r.2,(b.pred r.1).e⟩

theorem Inputs.claims (h : Inputs q st b) :
    CertifiedRun.claims st b.full = .ok ((writtenRefs q).zipIdx.map b.claim) := by
  rw [CertifiedRun.claims,h.generated,h.refs]
  simp only [List.zipIdx_map,List.mapM_map]
  apply map_ok
  rintro ⟨r,i⟩ mem
  have inside : r ∈ writtenRefs q := by
    rw [(List.mem_zipIdx mem).2.2]
    exact List.getElem_mem _
  obtain ⟨f,link⟩ := h.link r inside
  have atRef : Tr.statePred st b.full.model.S r.ref.expr = .ok (b.pred r) := b.atPred r inside
  simp only [Function.comp_apply,Prod.map,link.resolve,atRef,List.length_nil,Nat.zero_add,Bind.bind,Except.bind]
  rfl

theorem Parts.predicates (b : Parts q st) :
    ((writtenRefs q).zipIdx.map b.claim).map CertifiedRun.Claim.pred = b.full.model.M.invs := by
  have same := congrArg (List.map (fun r => (b.pred r).e)) (List.zipIdx_map_fst 0 (writtenRefs q))
  simpa only [List.map_map,Parts.claim,Parts.full,Parts.model,Function.comp_def] using same

theorem Parts.slots (b : Parts q st) :
    ((writtenRefs q).zipIdx.map b.claim).map (fun c => (c.key,c.unit,c.lo,c.hi,c.slot)) =
      (inventory q.program).map fun o =>
        (o.written.qualified,0,o.written.path.lo,o.written.path.hi,o.index) := by
  simp [writtenRefs,List.zipIdx_map,inventory,Parts.claim,List.map_map,Function.comp_def]

theorem inventory_written (q : Reading) :
    (inventory q.program).map Occurrence.written = writtenRefs q := by
  have same := congrArg (List.map Request.written) (List.zipIdx_map_fst 0 q.program.requests)
  simpa only [inventory,writtenRefs,Function.comp_def,List.map_map] using same

theorem inventory_map {α : Type} (q : Reading) (f : Reference → α) :
    (inventory q.program).map (fun o => f o.written) = (writtenRefs q).map f := by
  rw [← inventory_written,List.map_map]; rfl

run_cmd Induction.audit ``Inputs.claims
#print axioms Inputs.claims
end F0029.B0
