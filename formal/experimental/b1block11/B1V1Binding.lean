import ScalarAdmission
import B1Agreement

namespace B1.V1.Scheduled
open Surface

-- Neither the old textual scope nor a checked model defines the binding.
def Bound (g : Graph) (c : Scope.Invocation) (l : Layout) : Prop :=
  (classify g c).map (·.reading.layout) = some l

variable {g : Graph} {c : Scope.Invocation} {l l' : Layout} {h : Header} {q : Candidate}

theorem Bound.unique (a : Bound g c l) (b : Bound g c l') :
    l = l' ∧ l.binding = l'.binding := by
  have eq := Option.some.inj (Eq.trans (Eq.symm a) b)
  exact ⟨eq,congrArg Layout.binding eq⟩

theorem Bound.original (a : Bound g c l) :
    ∃ h q, Formed g c h q ∧ Within q.cost ∧ q.reading.layout = l := by
  obtain ⟨q,hit,eq⟩ := Option.map_eq_some_iff.mp a
  obtain ⟨⟨h,ok⟩,room⟩ := classify_iff.mp hit
  exact ⟨h,q,ok,room,eq⟩

theorem exactLayout (spec : Formed g c h q) :
    q.reading.layout.file = h.file ∧
    q.reading.layout.binding = Scope.Binding.ofInventory .engineLinked c h.inv := by
  have hit := spec.layout
  unfold Header.layout at hit
  obtain ⟨_,_,hit⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp hit
  rw [← Option.some.inj eq]
  exact ⟨rfl,rfl⟩

theorem Bound.identity (a : Bound g c l) :
    l.binding.model = c.model ∧ l.binding.options = c.options ∧ l.binding.mode = .engineLinked ∧
    ∃ h, header g c = some h ∧ l.file = h.file ∧
      l.binding = Scope.Binding.ofInventory .engineLinked c h.inv ∧
      l.binding.deadlock = Scope.DeadlockId.of h.inv.deadlock ∧
      h.inv.entries.map Scope.EntryOcc.restore = h.selected.entries := by
  obtain ⟨h,q,s,_,rfl⟩ := a.original
  obtain ⟨file,b⟩ := exactLayout s
  rw [b]
  exact ⟨rfl,rfl,rfl,h,s.original,file,rfl,rfl,h.restore⟩

end B1.V1.Scheduled
