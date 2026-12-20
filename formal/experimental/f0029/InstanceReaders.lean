import FamilyReaders
import ModelConstraints

/- G4 instance readers. Work on the original entry list, including any
final state filter. Neither the metadata fallback after expansion failure
nor selection on a graph with its constraints erased suffices here. -/
namespace F0029.Instance
open _root_.Surface Pipeline.Surface
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option Elab.async false

def suffix (c : Option Frame.Filters) := c.toList.map Frame.Filters.entry
def refs (c : Option Frame.Filters) := (c.map Frame.Filters.refs).getD []
def entries (h : Frame.Input) (c : Option Frame.Filters) := h.entries ++ suffix c

def requests (st : Check.St) (key : String) :=
  ((Tr.setting st key).map Tr.listOf).getD []

structure Reads (st : Check.St) (h : Frame.Input) (c : Option Frame.Filters) : Prop where
  expanded : Tr.entriesIn st = .ok (entries h c,0)
  stateful : Tr.stateless st = false
  init : Tr.setting st "init" = some h.init.expr
  next : Tr.setting st "next" = some h.next.expr
  initialPath : Tr.refPath h.init.expr = .ok (Family.path h.init)
  stepPath : Tr.refPath h.next.expr = .ok (Family.path h.next)
  assumptions : requests st "assumptions" = h.assumptions.refs.map Frame.Assumption.expr
  ordered : requests st "invariants" = h.invs.map Frame.Ref.expr
  filters : requests st "constraints" = (refs c).map Frame.Ref.expr
  policy : Tr.deadlockOf st = .ok h.deadlock

private def direct : ModelEntry → Prop
  | .spec .. => False
  | _ => True

private theorem noSpecs (h : Frame.Input) (c : Option Frame.Filters) :
    ∀ e ∈ entries h c, direct e := by
  intro e he
  cases e <;> try trivial
  rcases h with ⟨ds,bs,i,a,j,b,assumptions,tail⟩
  cases assumptions <;> cases tail <;> cases c <;>
    simp [entries,Frame.Input.entries,Frame.Tail.entries,Frame.Assumptions.entries,
      suffix,Frame.Filters.entry,Frame.Slot.properties,Frame.Slot.entry,
      Frame.Domain.entry,Frame.Binding.entry] at he

private abbrev Acc := List ModelEntry × Nat

private theorem collect (xs : List ModelEntry) (ok : ∀ e ∈ xs, direct e)
    (step : ModelEntry → Acc → Tr.E (ForInStep Acc))
    (add : ∀ x l, direct x → step x (l,0) = .ok (.yield (x :: l,0)))
    (acc : List ModelEntry) :
    forIn xs (acc,0) step = .ok (xs.reverse ++ acc,0) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨head,rest⟩ := List.forall_mem_cons.mp ok
    rw [List.forIn_cons,add _ _ head]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih rest _

theorem expanded {st : Check.St} {h c} (eq : st.model.entries = entries h c) :
    Tr.entriesIn st = .ok (entries h c,0) := by
  simp only [Tr.entriesIn]
  rw [eq]
  generalize body : (fun (_ : ModelEntry) (_ : Acc) => _) = step
  rw [collect _ (noSpecs h c) step, List.append_nil]
  · change Except.ok ((entries h c).reverse.reverse,0) = _
    rw [List.reverse_reverse]
  · intro x l hx
    rw [← body]
    cases x <;> first | rfl | contradiction

private def settings (h : Frame.Input) (c : Option Frame.Filters) :=
  h.initial.entry "init" h.init.expr :: h.step.entry "next" h.next.expr ::
    (h.assumptions.entries ++ h.tail.entries ++ suffix c)

theorem lookup {st : Check.St} {h c} (eq : st.model.entries = entries h c) (k : String) :
    Tr.setting st k = Tr.settingIn (settings h c) k := by
  have es : entries h c =
      h.domains.map Frame.Domain.entry ++ (h.given.map Frame.Binding.entry ++ settings h c) := by
    simp [entries,Frame.Input.entries,settings]
  simp only [Tr.setting,Tr.entriesOf,expanded eq,Except.toOption,Option.map,Option.getD,es]
  unfold Tr.settingIn
  rw [List.reverse_append,List.reverse_append,List.findSome?_append,List.findSome?_append]
  generalize get : (fun (_ : ModelEntry) => _) = find
  have ds : (h.domains.map Frame.Domain.entry).reverse.findSome? find = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro e he
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
    rw [← get]; rfl
  have bs : (h.given.map Frame.Binding.entry).reverse.findSome? find = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro e he
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp he)
    rw [← get]; rfl
  rw [ds,bs]
  cases List.findSome? find _ <;> rfl

theorem read {st : Check.St} {h c} (eq : st.model.entries = entries h c) : Reads st h c := by
  refine ⟨expanded eq,?_,?_,?_,rfl,rfl,?_,?_,?_,?_⟩
  · simp [Tr.stateless,eq,entries,Frame.Input.entries,Frame.Slot.entry]
  all_goals
    simp only [requests,Tr.deadlockOf,lookup eq]
    rcases h with ⟨ds,bs,i,a,j,b,assumptions,tail⟩
    cases assumptions <;> cases tail <;> cases c <;> rfl

run_cmd Induction.audit ``read
end F0029.Instance
