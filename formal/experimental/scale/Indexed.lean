import Certificate273.IRClosure

/- A location is only a hint. Neither key comparison nor the producer's list
   of proposed edges enters the soundness theorem. -/
namespace F0029.Indexed
open SpockIR Certificate273

abbrev Table := List (List Val)
abbrev Addr := Nat × Nat

def hit (t : Table) (y : Val) (i : Addr) : Bool :=
  match t[i.1]? with
  | none => false
  | some block =>
    match block[i.2]? with
    | none => false
    | some z => Val.eqB z y

theorem hit_mem {t : Table} {y : Val} {i : Addr} (h : hit t y i = true) :
    y ∈ t.flatten := by
  unfold hit at h
  split at h
  · cases h
  next block hb =>
    split at h
    · cases h
    next z hz =>
      have e := Val.eqB_sound z y h
      subst y
      exact List.mem_flatten.mpr ⟨block, List.mem_of_getElem? hb, List.mem_of_getElem? hz⟩

/-- Walk the evaluator's targets, including repeated ones. Zip would allow
    a short witness list to hide the last edge. -/
def targets (t : Table) : List Val → List Addr → Bool
  | [], [] => true
  | y :: ys, i :: rest => hit t y i && targets t ys rest
  | _, _ => false

theorem targets_mem {t : Table} {ys : List Val} {indices : List Addr}
    (h : targets t ys indices = true) : ∀ y ∈ ys, y ∈ t.flatten := by
  induction ys generalizing indices with
  | nil => simp
  | cons y ys ih =>
    cases indices with
    | nil => cases h
    | cons i rest =>
      simp only [targets, Bool.and_eq_true] at h
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hit_mem h.1
      · exact ih h.2 z hz

private theorem locate_ok {c : Ctx} {xs : List Val} {y : Val} (h : y ∈ xs) :
    locate xs y < (graph c xs).size ∧ (graph c xs).st (locate xs y) = y := by
  have lt : locate xs y < xs.length :=
    List.findIdx_lt_length_of_exists (p := fun x => decide (x = y))
      ⟨y, h, by simp⟩
  refine ⟨lt, (node_eq (c := c) lt).trans ?_⟩
  exact of_decide_eq_true (List.findIdx_getElem (xs := xs)
    (p := fun x => decide (x = y)) (w := lt))

private theorem getD_eq {xs : List Val} {j : Nat} (h : j < xs.length) :
    xs.getD j default = xs[j] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- Discharge the original Leslie graph check. Its node numbering is
    unchanged. The witnesses need not be the first occurrence in xs. -/
theorem closure_of_mem {c : Ctx} {xs : List Val}
    (starts : ∀ y ∈ (oracle c).inits, y ∈ xs)
    (edges : ∀ x ∈ xs, ∀ y ∈ (oracle c).succ x, y ∈ xs) :
    closure c xs = true := by
  unfold closure LeslieSim.LiveOracle.safeOK
  rw [Bool.and_eq_true]
  constructor
  · apply LeslieSim.allIdx_of_get
    intro j hj
    rw [Nat.zero_add]
    have m : (oracle c).inits.getD j default ∈ xs := by
      rw [getD_eq hj]
      exact starts _ (List.getElem_mem hj)
    obtain ⟨lt, eq⟩ := locate_ok (c := c) m
    unfold LeslieSim.LiveOracle.checkInit
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨lt, eq.trans (getD_eq hj)⟩, rfl⟩
  · apply List.all_eq_true.mpr
    intro n hn
    have hm : (graph c xs).st n ∈ xs :=
      node_mem (c := c) (states := xs) (List.mem_range.mp hn) rfl
    unfold LeslieSim.LiveOracle.checkNode
    rw [Bool.and_eq_true]
    refine ⟨rfl, ?_⟩
    apply LeslieSim.allIdx_of_get
    intro j hj
    rw [Nat.zero_add]
    have m := edges _ hm _ (List.getElem_mem hj)
    rw [← getD_eq hj] at m
    obtain ⟨lt, eq⟩ := locate_ok (c := c) m
    have target := eq.trans (getD_eq hj)
    unfold LeslieSim.LiveOracle.checkEdge
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨lt, target⟩, rfl⟩, rfl⟩

#print axioms targets_mem
#print axioms closure_of_mem
end F0029.Indexed
