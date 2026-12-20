import InstanceRangeGenerated
import FamilySegments

/- Body segments require freshness and give a pointwise edge equation. Neither
an empty declaration log nor equality of hash map representations follows. -/
namespace F0029.Instance.Case
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

def vacancy (x : Site) : Bool :=
  let p : Span := ⟨x.2.1,x.2.2⟩
  x.1 == 0 && !(Ranges.site limit.pos == x || record.fields.any (keyType.touches p) ||
    keyType.target.touches p)

theorem vacancyAt (p : Span) :
    vacancy (Ranges.site p) = true ↔ atEntry.tyAt.get? (Ranges.site p) = none := by
  rw [show atEntry.tyAt = declared.tyAt.insert (Ranges.site limit.pos) .int by kernel_rfl,
    Std.HashMap.get?_insert,written]
  cases p
  simp only [vacancy, Ranges.site, beq_self_eq_true, Bool.true_and, Bool.not_eq_true',
    Bool.or_assoc]
  have law (a b : Bool) :
      (a || b) = false ↔ (if a then some Check.Ty.int else if b then some .int else none) = none := by
    cases a <;> cases b <;> decide
  exact law _ _

theorem unused {xs : List Site} (ok : xs.all vacancy = true) :
    Free (capture atEntry) xs := by
  rintro ⟨i,lo,hi⟩ mem
  have v := List.all_eq_true.mp ok _ mem
  have zero : i = 0 := eq_of_beq (Bool.and_eq_true_iff.mp v).1
  subst i
  exact (vacancyAt ⟨lo,hi⟩).mp v

/-- Fresh writes protect even those integer sites that are not read
by the generated predicate. Retain the full summary for body translation. -/
theorem visit {hs} (seg : Segment nominal ownerId atEntry hs)
    (ok : seg.sites.all vacancy = true) (nd : seg.sites.Nodup) :
    ∃ l, Visits nominal ownerId atEntry hs (capture atEntry) l ∧
      Tracks seg.summary (capture atEntry) l ∧ Keeps l ∧
      ∀ x, l.refs.getD x [] = seg.outgoing x := by
  have free := unused ok
  obtain ⟨l,visits,track,other,graph⟩ := seg.run (capture atEntry) nd free
  refine ⟨l,visits,track,?_,?_⟩
  · intro p before
    have separate : Ranges.site p ∉ seg.sites := by
      intro mem
      have empty : atEntry.tyAt.get? (Ranges.site p) = none := free _ mem
      rw [before] at empty
      contradiction
    exact (other _ separate).trans before
  · intro x
    rw [graph]
    simp [capture,show atEntry.refs = {} by kernel_rfl]

theorem prefixFromSegment (seg : Segment nominal ownerId atEntry methods)
    {f : Notes → Notes} (recorded : seg.summary = some f)
    (ok : seg.sites.all vacancy = true) (nd : seg.sites.Nodup)
    (silent : ∀ x, seg.outgoing x = []) :
    ∃ l, notes l = f (notes (capture atEntry)) ∧ Keeps l ∧
      Front.run subject.1 subject.2 = .ok (completed l) ∧
      stateOf (completed l) = .ok (.def_ ownerId,shape) ∧
      typeOkOf (completed l) (.def_ ownerId) shape 0 = .ok (some generated) ∧
      Finite.Run.quoted.invs.head? = some generated.e := by
  obtain ⟨l,run,track,keep,graph⟩ := visit seg ok nd
  exact ⟨l,track f recorded,keep,prefixFromBodies run (fun x => (graph x).trans (silent x)) keep⟩

def roots := methods.map fun h => match h.2.body with
  | .mk _ e _ => Ranges.site e.sp

theorem availableRoots : roots.length = 3 ∧ Free (capture atEntry) roots ∧ roots.Nodup :=
  ⟨by kernel_rfl,unused (by kernel_rfl),of_decide_eq_true (by kernel_rfl)⟩

theorem rejectReuse : ¬ Free (capture atEntry) (Ranges.site keyType.target.upper :: roots) ∧
    ¬ Free (capture atEntry) (Ranges.site limit.pos :: roots) := by
  constructor
  · intro free
    have no := (vacancyAt _).mpr (free _ (.head _))
    rw [show vacancy (Ranges.site keyType.target.upper) = false by kernel_rfl] at no
    contradiction
  · intro free
    have hit := (free _ (.head _)).symm.trans entry.2.2.2.2.1
    contradiction

/-- Executable feasibility check on *all* type writes, separate from
the proof of freshness for the root expressions. -/
private def inspectWrites : Option (Nat × Nat × Bool × Bool) := do
  let .ok ([],t) := Check.defineCallables.run atEntry | none
  let xs := (t.typed.toList.drop atEntry.typed.size).map fun row => Ranges.site row.2.1
  return (xs.length,t.tyAt.size - atEntry.tyAt.size,xs.all vacancy,decide xs.Nodup)

#guard inspectWrites == some (106,106,true,true)
#print axioms prefixFromSegment
#print axioms availableRoots
#print axioms rejectReuse
run_cmd Induction.audit ``prefixFromSegment
run_cmd Induction.audit ``availableRoots
run_cmd Induction.audit ``rejectReuse
end F0029.Instance.Case
