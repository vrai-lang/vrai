import InstanceRustSettings

namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (headerKey)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000
set_option cbv.maxSteps 260000
attribute [local cbv_opaque] String.hash Std.HashMap.toList

/-- A finite header check, using the outgoing edges proved by the
    recording visits. A table miss cannot certify an omitted action. -/
def leaves (out : String → List String) (caller : String) : Bool :=
  decide ((out caller).length < checkDepth) &&
    (out caller).all fun key => !(key == caller) && (out key).isEmpty

theorem shallowTables {ns id hs s t last}
    (a : Tables ns id hs s t) (same : St.callables last = t.callables)
    (out : String → List String) (graph : ∀ x, last.refs.getD x [] = out x)
    (ok : hs.all (fun h => leaves out (headerKey h)) = true) : Shallow last := by
  intro x ps ret hit
  by_cases mem : x ∈ hs.map headerKey
  · obtain ⟨h,hm,rfl⟩ := List.mem_map.mp mem
    have test := List.all_eq_true.mp ok h hm
    simp only [leaves,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      Bool.not_eq_true',List.isEmpty_iff] at test
    simp only [graph]
    exact test
  rw [same] at hit
  have none : t.callables.get? x = none := (a.absent x mem).1
  change t.callables.get? x = _ at hit
  rw [none] at hit
  contradiction

theorem recordingGraph (s : St) (post : recordedPost s) :
    Shallow (withSettings true s) := by
  obtain ⟨v,rfl,_,edges⟩ := post
  obtain ⟨_,_,same,refs,_⟩ := lowerFrame (putLog Instance.Run.declared v)
  exact shallowTables Instance.Run.tables same restPart.outgoing
    (fun x => by rw [refs]; exact edges x) (by kernel_rfl)

theorem shallowStar {s : St} {root : String} {ns : List String}
    (edges : ∀ x, s.refs.getD x [] = if root = x then ns else [])
    (small : ns.length < checkDepth) (apart : root ∉ ns) : Shallow s := by
  intro x _ _ _
  by_cases eq : root = x
  · subst x
    simp only [edges,↓reduceIte]
    refine ⟨small,fun n hn => ?_⟩
    have ne : root ≠ n := fun h => apart (h.symm ▸ hn)
    simp [ne,Ne.symm ne]
  · simp [edges,eq,checkDepth]

theorem plainGraph : Shallow plainLast := by
  have empty : before.refs = {} := by cbv
  have test : chosenPlan.2.2.length < checkDepth ∧
      chosenPlan.2.2.contains chosenPlan.2.1 = false := by cbv
  have apart : chosenPlan.2.1 ∉ chosenPlan.2.2 :=
    fun h => Bool.eq_false_iff.mp test.2 (List.contains_iff_mem.mpr h)
  refine shallowStar ?_ test.1 apart
  intro x
  change dispatched.refs.getD x [] = _
  unfold dispatched
  rw [emittedEdges,empty]
  simp

#print axioms recordingGraph
#print axioms plainGraph
run_cmd Induction.audit ``recordingGraph
run_cmd Induction.audit ``plainGraph

/-- Reintroducing a self edge on the selected action invalidates the graph
    condition even when its declaration and the rest of the log are intact. -/
theorem rejectSelf (v : Log) :
    let s := withSettings true (putLog Instance.Run.declared v)
    let x := key Instance.Run.header.next
    ¬Shallow {s with refs := s.refs.insert x [x]} := by
  intro s x
  have hit := (Instance.Run.tables.hit Instance.Run.targets.next).1
  have same : s.callables = Instance.Run.declared.callables :=
    (lowerFrame (putLog Instance.Run.declared v)).2.2.1
  apply rejectCycle (a := x) (ps := [.def_ Instance.Run.idx]) (ret := .def_ Instance.Run.idx)
  · change s.callables.get? x = _
    rw [same]
    exact hit
  · change x ∈ (s.refs.insert x [x]).getD x []
    simp

theorem postShallow {r : Bool} {s : St} (post : bodyPost r s) :
    Shallow (withSettings r s) := by
  cases r with
  | false => exact plainGraph
  | true => exact recordingGraph s post

def output (r : Bool) (s : St) := lastState r (chosenInfo,withSettings r s)

theorem residual (r : Bool) : ∃ s, bodyPost r s ∧ Residual r (output r s) := by
  obtain ⟨s,b,p⟩ := swept r
  exact ⟨s,p,s,chosenInfo,withSettings r s,b,configured p,postShallow p,rfl⟩

theorem plainResidual : Residual false plainLast := by
  obtain ⟨s,_,ok⟩ := residual false
  exact ok

theorem recordingResidual : ∃ v, notes v = bodyNotes ∧
    (∀ x, v.refs.getD x [] = restPart.outgoing x) ∧
    Residual true (output true (putLog Instance.Run.declared v)) := by
  obtain ⟨s,p,ok⟩ := residual true
  obtain ⟨v,rfl,n,e⟩ := show recordedPost s from p
  exact ⟨v,n,e,ok⟩

theorem accepted (r : Bool) : ∃ s, checkModel capture.1.graph capture.1.id.model r = .ok s := by
  obtain ⟨_,_,ok⟩ := residual r
  exact ⟨_,ok.accepts⟩

#print axioms rejectSelf
#print axioms accepted
run_cmd Induction.audit ``rejectSelf
run_cmd Induction.audit ``plainResidual
run_cmd Induction.audit ``recordingResidual
run_cmd Induction.audit ``accepted


end F0029.RustSearch.Kernel
