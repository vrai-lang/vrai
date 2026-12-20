import SpecializationDiscoveryEvidence

/-! Project a discovered vocabulary onto SI-05. This is still a statement
about catalog batches. No equality of whole source models is implied. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

/-- Shared boundary with #580. An inventory function over original syntax
receives the original ModelItem with its written entries and spans. -/
theorem Extracted.selected {g name budget i} (h : Extracted g name budget i) :
    ∃ f, g.files.head? = some f ∧ f.path = g.entry ∧
      F0029.Frame.named f.ast.items name = [i.source.written] ∧
      resolveModel f.ast name = .ok i.source.model ∧
      mkUnits f.ast g = .ok i.source.units := by
  obtain ⟨f,head,path,_,_,_,named,resolved,us⟩ := read_origin h.source
  exact ⟨f,head,path,named,resolved,us⟩

/-- A smaller budget cannot silently compare a prefix. -/
theorem Extracted.exhausted {g name budget i} (h : Extracted g name budget i)
    (n : Nat) (short : n < i.first) :
    discover g name n = .error (.exhausted i.first 1) := by
  obtain ⟨s,vs,dec,scope,defs,v,hs⟩ := h.traversal
  simp only [discover,h.source,dec,scope,↓reduceIte,defs,v,Bind.bind,Except.bind,hs,
    Inventory.check,h.test,Bool.not_true,Bool.false_eq_true]
  simp [show ¬i.first ≤ min n checkDepth from fun le =>
    Nat.not_le.mpr short (Nat.le_trans le (Nat.min_le_left ..))]

def schedule (xs : List Hit) := xs.map (·.result.call)

theorem schedule_sub {xs : List Hit} {i : Inventory} (sub : xs ⊆ i.hits) :
    schedule xs ⊆ i.calls := List.map_subset _ sub

/-- Select one original occurrence. Reordering, adding and repeating
other calls preserves its body under a common environment and enclosing
model. Both batches use only calls extracted from the source. -/
theorem Extracted.project {g name budget i} (h : Extracted g name budget i)
    {hit : Hit} (m : hit ∈ i.hits) :
    ∃ f, (hit.result.spec i.defs).owner.methods[hit.result.member]? = some f ∧
      f.method = hit.visit.site.member.text ∧
      ∀ xs ys : List Hit, xs ⊆ i.hits → ys ⊆ i.hits → hit ∈ xs → hit ∈ ys →
      ∀ fuel ρ (plug : TypedTLA.Expr → Pipeline.Model),
        let k := (hit.result.spec i.defs).key f
        observeCode ρ plug (i.c.batch.code (schedule xs) k fuel) =
          observeCode ρ plug (i.c.batch.code (schedule ys) k fuel) := by
  obtain ⟨_,_,_,each⟩ := h.each
  obtain ⟨_,_,sel,_⟩ := occurrence_origin (each hit m)
  obtain ⟨f,member,nm,_⟩ := selected_method sel
  refine ⟨f,member,nm,?_⟩
  intro xs ys sx sy hx hy fuel ρ plug
  exact h.accepted.observations (schedule_sub sx) (schedule_sub sy)
    (p := hit.result.call) (q := hit.result.call) (List.mem_map_of_mem hx)
    (List.mem_map_of_mem hy) rfl (List.mem_of_getElem? member) fuel ρ plug

end Independence.Discovery
