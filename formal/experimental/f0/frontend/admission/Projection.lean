import Admission

namespace Frontend
open SourceSem Surface

theorem exact_view {g m p} (h : project g m = .ok p) :
    ∃ u items x, entryItems g = .ok (u,items) ∧ selectModel m items = .ok x ∧
      validate items x.entries = .ok () ∧ p = view g m x.entries := by
  unfold project at h
  split at h <;> try contradiction
  rename_i u items hi
  split at h <;> try contradiction
  rename_i x hx
  split at h <;> try contradiction
  rename_i hv
  cases h
  exact ⟨u,items,x,hi,hx,hv,rfl⟩

theorem no_restrictions {items es} (h : validate items es = .ok ()) :
    ∀ e ∈ es, restricted e ≠ true := by
  unfold validate at h
  split at h <;> try contradiction
  rename_i noneFound
  exact List.find?_eq_none.mp noneFound

theorem identity {g m p} (h : project g m = .ok p)
    (empty : p.metadata.excluded = []) : p.graph = g := by
  obtain ⟨_,_,x,_,_,_,rfl⟩ := exact_view h
  change (partition x.entries).excluded = [] at empty
  simp [view,empty]

theorem accounted (es : List ModelEntry) (x : ModelEntry × Nat) :
    x ∈ es.zipIdx ↔ x ∈ (partition es).checked ∨ x ∈ (partition es).excluded := by
  cases h : excluded x.1 <;> simp [partition,h]

theorem retains (es : List ModelEntry) :
    (partition es).checked.map Prod.fst = es.filter (!excluded ·) := by
  rw [partition]
  change (es.zipIdx.filter ((fun e => !excluded e) ∘ Prod.fst)).map Prod.fst = _
  rw [← List.filter_map, List.zipIdx_map_fst]

/-- State safety on the canonical input. No property is inferred from metadata.
The existential requires a successful validation for this exact graph and name. -/
def ViewSafe (g : Graph) (m : String) : Prop :=
  ∃ p, project g m = .ok p ∧ Safe p.graph m

def candidate (g : Graph) (m : String) : Graph :=
  ((project g m).toOption.map (·.graph)).getD g

theorem establish (g m) (ok : (project g m).toOption.isSome)
    (safe : Safe (candidate g m) m) : ViewSafe g m := by
  unfold candidate at safe
  cases h : project g m with
  | error e => simp [h, Except.toOption] at ok
  | ok p => exact ⟨p,h,by simpa [h, Except.toOption] using safe⟩

theorem reachable_safety {g m p c starts} (h : project g m = .ok p)
    (loaded : load p.graph m = .ready c starts) (safe : ViewSafe g m) :
    ∀ v, Reachable c starts v → diagnose c v = .ok none := by
  obtain ⟨q,eq,s⟩ := safe
  rw [h] at eq
  cases eq
  unfold Safe at s
  rw [loaded] at s
  exact s

/-- A run selected by any additional trace condition only visits states
covered by unconditional safety. Diagnose uses the full transition relation,
including faults and the unchanged deadlock setting. -/
theorem safety_projection {g m p c starts} (h : project g m = .ok p)
    (loaded : load p.graph m = .ready c starts) (safe : ViewSafe g m)
    (run : Nat → Val) (init : run 0 ∈ starts)
    (steps : ∀ i, Follows c (run i) (run (i+1))) :
    ∀ i, diagnose c (run i) = .ok none := by
  intro i
  apply reachable_safety h loaded safe
  induction i with
  | zero => exact .start init
  | succ i ih => exact .step ih (steps i)

end Frontend
