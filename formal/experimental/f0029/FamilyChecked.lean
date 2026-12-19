import FamilyActions

namespace F0029.Induction.Run
open _root_.Surface Family.Decl

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

-- sourceOrder checks the position of every derivation against the export.
def program (xs : List Ident) :=
  ((initializer xs).join (otherBodies xs)).join ((dispatcher xs).join (predicates xs))

theorem sourceOrder : ([initHeader] ++ remaining) ++ ([nextHeader] ++ afterNext) = methods := by
  rw [show [initHeader] ++ remaining = beforeNext by kernel_rfl]
  exact order

theorem distinctSites (xs : List Ident) : (program xs).sites.Nodup :=
  of_decide_eq_true (by kernel_rfl)

theorem safeGraph (xs : List Ident) :
    recursionOK methods (program xs).outgoing 16 = true := by kernel_rfl

/-- Expose the actual final checker state, including the definitions,
selected model and ordered references, before checkModelInfo clears effects. -/
theorem checkerAcceptance (n : Nat) (pos : 0 < n) :
    let xs := labels n
    let h := specialized xs
    ∃ u v, Accepted methods h (initial xs) (declared xs) u v ∧
      Check.checkModelInfo (graphAt n) request.2 true false =
        .ok ({invariants := h.invs.map key, deadlock := h.deadlock}, {v with effects := []}) := by
  let xs := labels n
  have empty : (declared xs).tyAt = {} ∧ (declared xs).refs = {} := by
    unfold declared
    rw [Methods.frame,(typedAt _).frame]
    exact ⟨rfl,rfl⟩
  obtain ⟨last,blocks,out⟩ := (program xs).replay empty (distinctSites xs)
  rw [sourceOrder] at blocks
  exact ⟨_,_,acceptAt n pos last blocks _ out 16 (by decide) (safeGraph xs)⟩

#print axioms checkerAcceptance
run_cmd audit ``safeGraph
run_cmd audit ``distinctSites
run_cmd audit ``checkerAcceptance

/-- Agreement at the actual successful end states of two runs. -/
theorem finalIdentity (n m : Nat) (pos : 0 < n) (pos' : 0 < m) :
    ∃ u v u' v',
      Accepted methods (specialized (labels n)) (initial (labels n)) (declared (labels n)) u v ∧
      Accepted methods (specialized (labels m)) (initial (labels m)) (declared (labels m)) u' v' ∧
      (∀ x, v.callables.get? x = v'.callables.get? x ∧ v.fnDefs.get? x = v'.fnDefs.get? x) ∧
      ∀ p ∈ refs header, v.resAt.get? (site p) = v'.resAt.get? (site p) ∧
        Pipeline.Surface.Tr.refFn v p.expr = Pipeline.Surface.Tr.refFn v' p.expr := by
  obtain ⟨u,v,a,_⟩ := checkerAcceptance n pos
  obtain ⟨u',v',b,_⟩ := checkerAcceptance m pos'
  refine ⟨u,v,u',v',a,b,?_,?_⟩
  · intro x
    rw [a.calls,b.calls,a.defs,b.defs]
    exact (tableIdentity n m x).2
  · intro p mem
    obtain ⟨l,f,src,hit⟩ := a.resolution.reference p mem
    obtain ⟨l',g,src',hit'⟩ := b.resolution.reference p mem
    have eq := Option.some.inj (src.symm.trans src')
    subst g
    exact ⟨l.1.trans l'.1.symm,hit.trans hit'.symm⟩

theorem finalControls (n : Nat) (pos : 0 < n) :
    ∃ u v, Accepted methods (specialized (labels n)) (initial (labels n)) (declared (labels n)) u v ∧
      ∀ p ∈ refs header, linked v p ∧ ¬linked (corrupt v p "") p ∧ ¬linked (missing v p) p ∧
        (Pipeline.Surface.Tr.refFn (missing v p) p.expr).toOption = none := by
  obtain ⟨u,v,a,_⟩ := checkerAcceptance n pos
  refine ⟨u,v,a,?_⟩
  intro p mem
  apply mutations a.resolution p mem
  intro e
  have len := congrArg String.length e
  simp [key,show "::".length = 2 by decide] at len
  omega

#print axioms finalIdentity
#print axioms finalControls
run_cmd audit ``finalIdentity
run_cmd audit ``finalControls

end F0029.Induction.Run
