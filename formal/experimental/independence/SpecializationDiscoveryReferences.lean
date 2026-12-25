import SpecializationDiscoveryExecution
import SpecializationDiscoveryProjection

/-! Reconcile both production records. The reference lists preserve order and multiplicity. The path table pins each occurrence to a particular span. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

abbrev Address := Nat × Nat × Nat

def Hit.address (h : Hit) : Address :=
  let p := h.visit.site
  (p.caller,p.path.span.lo,p.path.span.hi)

def Hit.key (ds : List Definition) (h : Hit) : String :=
  let r := h.result.spec ds
  s!"{r.name}::{h.visit.site.member.text}"

theorem Hit.selected_key {g name n i h} (x : Extracted g name n i) (m : h ∈ i.hits) :
    ∃ f, (h.result.spec i.defs).owner.methods[h.result.member]? = some f ∧
      h.key i.defs = (h.result.spec i.defs).key f := by
  obtain ⟨_,_,_,each⟩ := x.each
  obtain ⟨_,_,sel,_⟩ := occurrence_origin (each h m)
  obtain ⟨f,member,nm,_⟩ := selected_method sel
  exact ⟨f,member,by simp only [key,Spec.key,nm]⟩

def paths (s : St) : List (Address × String) := s.resAt.toList.filterMap fun
  | (a,.fn k) => some (a,k)
  | _ => none

def references (s : St) : Option (List (String × String)) := do
  let blocks ← (List.range s.units.size).mapM fun u => do
    let (fs,_) ← ((inUnit u fnItems).run s).toOption
    let groups ← fs.mapM fun (owner,iface,f) => do
      let (k,_) ← ((inUnit u (callableKey owner f iface)).run s).toOption
      return (s.refs.getD k []).map (k,·)
    return groups.flatten
  return blocks.flatten

def Inventory.edges (i : Inventory) := i.hits.map fun h => (h.visit.enclosing,h.key i.defs)
def Inventory.records (i : Inventory) := i.hits.map fun h => (h.address,h.key i.defs)

def matchesPath (s : St) (a : Address) (key : String) : Bool :=
  match s.resAt.get? a with
  | some (.fn k) => k == key
  | _ => false

def referencesOK (i : Inventory) (r : Execution) : Bool :=
  let s := r.callersDone
  decide (i.hits.map Hit.address).Nodup &&
    decide (List.Perm (paths s) i.records) &&
    references s == some i.edges &&
    (s.refs.toList.flatMap Prod.snd).length == i.hits.length &&
    i.hits.all fun h =>
      matchesPath s h.address (h.key i.defs) && matchesPath r.recording h.address (h.key i.defs)

structure References (i : Inventory) (r : Execution) : Prop where
  distinct : (i.hits.map Hit.address).Nodup
  complete : List.Perm (paths r.callersDone) i.records
  order : references r.callersDone = some i.edges
  count : (r.callersDone.refs.toList.flatMap Prod.snd).length = i.hits.length
  reads : ∀ h ∈ i.hits, r.callersDone.resAt.get? h.address = some (.fn (h.key i.defs)) ∧
    r.recording.resAt.get? h.address = some (.fn (h.key i.defs))

theorem references_sound {i r} (h : referencesOK i r = true) : References i r := by
  have readPath {s a k} (ok : matchesPath s a k = true) : s.resAt.get? a = some (.fn k) := by
    unfold matchesPath at ok
    split at ok <;> simp_all
  simp only [referencesOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨distinct,complete⟩,order⟩,count⟩,each⟩ := h
  exact ⟨distinct,complete,order,count,fun a m =>
    ⟨readPath (each a m).1,readPath (each a m).2⟩⟩

end Independence.Discovery
