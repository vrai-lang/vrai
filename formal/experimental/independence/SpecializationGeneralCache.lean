import SpecializationGeneralAllocation

/-! Separate resolution effects from cache lookup. Both hits and misses
may extend the observation tables before inspecting the resolved tuple. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

variable {c : Catalog} {q : Call} {s t : St}

structure Ready (c : Catalog) (s : St) : Prop where
  reg : Registry c s
  ordinary : Ordinary s
  tables : Tables s
  outer : s.tySubst = []

theorem Ready.renew (h : Ready c s) (x : Extends s (refresh s t) q) :
    Ready c (refresh s t) :=
  ⟨⟨h.reg.units,h.reg.structs,h.reg.methods,h.reg.types⟩,x.ordinary,x.tables,h.outer⟩

theorem Ready.prepare (h : Ready c s) (well : c.Well) (v : q.Valid c) :
    ∃ t, Extends s (refresh s t) q ∧
      (instGeneric (c.owner q.target).key (c.request q).args q.span).run
        {s with cur := q.caller} =
      (instTysAt (checkDepth-1) (c.owner q.target).key (c.spec q).args q.span).run
        {refresh s t with cur := q.caller} := by
  have hb : Builtins {s with cur := q.caller} :=
    Registry.builtins (c := c) ⟨h.reg.units,h.reg.structs,h.reg.methods,h.reg.types⟩
      well v.1 (by simp [h.outer])
  obtain ⟨t,hr,ext⟩ := resolve v h.ordinary h.tables hb (checkDepth-6)
  have found : s.genericStructs.get? (c.owner q.target).key =
      some ((c.owner q.target).item,q.target) := by
    rw [h.reg.structs]
    exact well.present v.2.1 structureAt
  refine ⟨t,ext,?_⟩
  change (instGenericAt ((checkDepth-1)+1) _ _ _).run _ = _
  rw [instGenericAt.eq_def]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,found,v.arity.1,bne_self_eq_false,
    Bool.false_eq_true,↓reduceIte]
  erw [hr]
  rfl

theorem Ready.hit (h : Ready c s) (well : c.Well) (v : q.Valid c)
    (hit : s.monoTypes.lookup (c.spec q).id = some (.def_ i)) (done : i ∈ s.monoDone) :
    ∃ t, Extends s (refresh s t) q ∧
      (c.request q).enqueue.run s = .ok ((),refresh s t) := by
  obtain ⟨t,ext,eq⟩ := h.prepare well v
  refine ⟨t,ext,?_⟩
  let z := {refresh s t with cur := q.caller}
  have inner : (instTysAt (checkDepth-1) (c.owner q.target).key (c.spec q).args q.span).run z =
      .ok (.def_ i,z) := by
    change (instTysAt ((checkDepth-2)+1) _ _ _).run _ = _
    change z.monoTypes.lookup ((c.owner q.target).key,(c.spec q).args) = _ at hit
    rw [instTysAt.eq_def]
    simp only [StateT.run_bind,StateT.run_get,pure_bind,hit]
    rfl
  refine Chain.afterRun (inUnit_ok (eq.trans inner)) ?_
  change (ensureMonoAt ((checkDepth-1)+1) i).run (refresh s t) = _
  have yes : (refresh s t).monoDone.contains i = true := List.contains_iff_mem.mpr done
  rw [ensureMonoAt.eq_def]
  simp only [StateT.run_bind,StateT.run_get,pure_bind,yes,↓reduceIte]
  rfl

theorem Ready.miss (h : Ready c s) (well : c.Well) (v : q.Valid c)
    (miss : s.monoTypes.lookup (c.spec q).id = none) :
    ∃ t, Extends s (refresh s t) q ∧
      (c.request q).enqueue.run s =
        (ensureMono s.types.size).run (alloc (refresh s t) (c.spec q)) := by
  obtain ⟨t,ext,eq⟩ := h.prepare well v
  refine ⟨t,ext,?_⟩
  let z := {refresh s t with cur := q.caller}
  have found : z.genericStructs.get? (c.owner q.target).key =
      some ((c.owner q.target).item,q.target) := by
    change s.genericStructs.get? _ = _
    rw [h.reg.structs]
    exact well.present v.2.1 structureAt
  have tables : Tables z := ⟨ext.tables.names,ext.tables.entries⟩
  have inner := freshAlloc v tables found miss (checkDepth-3)
  exact Chain.afterRun (inUnit_ok (eq.trans inner)) rfl

end Independence.General
