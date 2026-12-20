import SpecializationDiscoveryReferences

/-! Compare ordered allocations and every actually polled job, with the declaring unit and original substitution binders. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def shifted (offset : Nat) : Ty → Ty
  | .def_ n => .def_ (offset+n)
  | t => t

def allocations (i : Inventory) (offset : Nat) :=
  i.work.seen.map fun (id,t) => (id,shifted offset t)

def allocated (i : Inventory) (offset : Nat) (s : St) : Bool :=
  s.monoTypes == allocations i offset &&
  s.types.size == offset + i.work.count &&
  s.monoDone == (List.range' offset i.work.count).reverse &&
  i.work.jobs.all fun j => s.monoOrigin.get? (offset+j.slot) == some j.spec.id

abbrev Stamp := String × Nat × Ty × List (String × Ty) × String

def stamp (p : Pending) : Stamp := (p.key,p.unit,p.owner,p.subst,p.item.name.text)

def expected (g : Graph) (i : Inventory) (offset : Nat) (j : Job) : Option Stamp := do
  let d ← i.defs[j.spec.unit]?
  let .impl imp ← d.location.read g | none
  let xs := imp.typeParams.map (·.text)
  guard (xs.length == j.spec.args.length)
  return (j.key,d.unit,.def_ (offset+j.slot),xs.zip j.spec.args,j.decl.method)

def queuesOK (g : Graph) (i : Inventory) (r : Execution) : Bool :=
  match declare.run i.source.start with
  | .error _ => false
  | .ok (_,s) =>
    let n := s.types.size
    allocated i n r.callersDone && allocated i n r.recording &&
    i.work.jobs.mapM (expected g i n) == some (r.callersDone.pending.map stamp) &&
    r.first.polls.map (Option.map stamp) == (r.callersDone.pending.map (some ∘ stamp) ++ [none]) &&
    r.first.state.pending.isEmpty && r.lowered.pending.isEmpty &&
    r.second.polls.all Option.isNone &&
    r.second.polls.length == 1 && r.second.state.pending.isEmpty && r.recording.pending.isEmpty

structure Allocated (i : Inventory) (offset : Nat) (s : St) : Prop where
  exactTypes : s.monoTypes = allocations i offset
  size : s.types.size = offset + i.work.count
  done : s.monoDone = (List.range' offset i.work.count).reverse
  origin : ∀ j ∈ i.work.jobs, s.monoOrigin.get? (offset+j.slot) = some j.spec.id

theorem allocated_sound {i n s} (h : allocated i n s = true) : Allocated i n s := by
  simp only [allocated,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

structure Queues (g : Graph) (i : Inventory) (r : Execution) (s : St) : Prop where
  declared : declare.run i.source.start = .ok ((),s)
  start : Allocated i s.types.size r.callersDone
  final : Allocated i s.types.size r.recording
  initial : i.work.jobs.mapM (expected g i s.types.size) = some (r.callersDone.pending.map stamp)
  visits : r.first.polls.map (Option.map stamp) = r.callersDone.pending.map (some ∘ stamp) ++ [none]
  empty : r.first.state.pending = [] ∧ r.lowered.pending = [] ∧
    r.second.polls = [none] ∧ r.second.state.pending = [] ∧ r.recording.pending = []

theorem queues_sound {g i r} (h : queuesOK g i r = true) : ∃ s, Queues g i r s := by
  unfold queuesOK at h
  split at h <;> try contradiction
  rename_i _ _ s dec
  simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff,List.all_eq_true,Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,init⟩,vis⟩,e⟩,f⟩,all⟩,len⟩,z⟩,last⟩ := h
  obtain ⟨x,one⟩ := List.length_eq_one_iff.mp len
  exact ⟨s,dec,allocated_sound a,allocated_sound b,init,vis,e,f,
    by rw [one,all x (by simp [one])],z,last⟩

private theorem mapped_length {xs : List Job} {f : Job → Option Stamp} {ys}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => cases Option.some.inj h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨_,_,k⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs,e,out⟩ := Option.bind_eq_some_iff.mp k
    cases Option.some.inj out
    exact congrArg Nat.succ (ih e)

theorem Queues.cost {g i r s} (h : Queues g i r s) :
    r.first.polls.length = i.first ∧ r.second.polls.length = 1 := by
  have len := congrArg List.length h.visits
  have initial := mapped_length h.initial
  simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at len initial
  rw [initial] at len
  exact ⟨len,
    by rw [h.empty.2.2.1]; rfl⟩

end Independence.Discovery
