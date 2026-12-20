import FamilyTerms

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

theorem int_term {d cx t a n p Φ Γ} (r : Recorded cx t a) (bv : bvAt cx p = none) :
    Term cx (d+1) (.mk (.int n) p) (Tm.intLit (Φ := Φ) (Γ := Γ) n) := by
  unfold Term
  rw [tr.eq_def]
  simp only [r.no,bv]
  rfl

theorem literal_bound {cx t a n p key Γ} (r : Recorded cx t a)
    (hit : cx.st.boundExprs.get? key = some (boundLit n p,0,false))
    (bv : bvAt {cx with unit := 0, locals := [], self := none} p = none) :
    trBound 1000 .empty Γ cx key = .ok (Tm.intLit n,false) := by
  rw [trBound.eq_def]
  simp only [hit]
  have r' : Recorded {cx with unit := 0, locals := [], self := none} t a :=
    ⟨rfl,r.plain,r.book,r.tables⟩
  have value := Term.expect (Φ := .empty) (Γ := Γ) (d := 998) rfl
    (int_term (d := 997) (n := n) r' bv)
  unfold boundLit
  rw [value]
  rfl

run_cmd Induction.audit ``int_term
run_cmd Induction.audit ``literal_bound

end F0029.Family.Decl
