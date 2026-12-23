import StockSteps

namespace Stock.Family
open SourceSem Ledger InductiveFrame
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def readyPair (l : Loaded) :
    Option {p : Ctx × List Val // l = .ready p.1 p.2} :=
  match l with
  | .ready c xs => some ⟨(c,xs),rfl⟩
  | _ => none

private theorem loaded {g m c starts} (h : load g m = .ready c starts) :
    F0.loaded g m = some ⟨(c,starts),h⟩ := by
  change readyPair (load g m) = _
  generalize load g m = l at h ⊢
  subst l
  rfl

-- Connect the symbolic certificate to the same reader as the fixed example.
theorem evidence (n : Int) (lo : 0 ≤ n) (hi : n ≤ maxI64) :
    Evidence (family n true) Obligations := by
  refine ⟨instanceOf n true lo hi,plan n true,?_,extracted n true lo hi,
    bridge n true,fun _ => rfl,obligations n lo hi⟩
  change (do
    let p ← F0.loaded (op n true) "conserved"
    pure (Input.mk seed.metadata (annotation n true) p.val.1 p.val.2 p.property)) = _
  rw [loaded (binding n true lo hi)]
  rfl

private theorem invariant (n : Int) (lo : 0 ≤ n) (hi : n ≤ maxI64)
    (v : Val) (path : Reachable (context n true) [row ⟨n,0⟩] v) :
    ∃ s, v = row s ∧ (plan n true).candidate.holds s := by
  have o := obligations n lo hi
  induction path with
  | start h => exact ⟨_,List.mem_singleton.mp h,o.initial⟩
  | step _ edge ih =>
    obtain ⟨s,rfl,h⟩ := ih
    have x : 0 ≤ s.free := h.2.2.1
    have y : 0 ≤ s.held := h.2.2.2
    have sum : s.free + s.held = n := h.2.1
    have move := (follows hi x y (Int.le_of_eq sum)).mp edge
    unfold moves at move
    rcases List.mem_append.mp move with r | c
    · split at r
      · rename_i enabled
        exact ⟨_,List.mem_singleton.mp r,o.reservePreserved s h enabled
          (o.reserveDefined s h enabled)⟩
      · contradiction
    · split at c
      · rename_i enabled
        exact ⟨_,List.mem_singleton.mp c,o.cancelPreserved s h enabled
          (o.cancelDefined s h enabled)⟩
      · contradiction

#time theorem conservation (n : Int) (lo : 0 ≤ n) (hi : n ≤ maxI64) :
    ViewSafe (family n true) "conserved" ∧
    ∀ v, Reachable (context n true) [row ⟨n,0⟩] v →
      ∃ s : Counts, v = row s ∧ s.valid ∧ s.free + s.held = n ∧
        0 ≤ s.free ∧ 0 ≤ s.held ∧ s.held ≤ n := by
  constructor
  · obtain ⟨p,q,_,_,d,_,o⟩ := evidence n lo hi
    exact ⟨_,p.accepted,establish p.ready d o⟩
  · intro v path
    obtain ⟨s,rfl,h⟩ := invariant n lo hi v path
    exact ⟨s,rfl,h.1,h.2.1,h.2.2.1,h.2.2.2,(obligations n lo hi).capacity s h⟩

end Stock.Family
