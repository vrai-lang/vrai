import V11FastC
import V11TemporalSplit
import V11ConfinedCert

/-! A table that `V11FastC` checks by slot has every state within the constraints, so one closure serves the states, the
steps, the refinements and each property of `V11ConfinedCert`. -/

namespace F0.V11

theorem FastC.inside {c : Context} {all ns} (first : FastC.starts c all ns = true) (body : FastC.Covered c all all) :
    ∀ v, c.Within v → all.Mem v := by
  simp only [FastC.starts, Bool.and_eq_true] at first
  have only : ∀ {from_ w}, Lands c all from_ w → c.lets from_ w = .ok true → all.Mem w := by
    intro from_ w h ok
    rcases h with h | h
    · exact h.1
    · rw [h.1] at ok; cases ok
  intro v h
  induction h with
  | start h ok => exact only (FastC.lands_all first.2.2 _ h) ok
  | step _ e ok ih =>
    obtain ⟨_, ws, l, k⟩ := body _ ih
    simp only [Program.edges, l, mem_dedup] at e
    exact only (k _ e) ok


/-! Factor the suffix checks into one pass over the safety slices and a
check of the smaller products. The result is the same `provesQ` boolean. -/

namespace SuffixQ

/-- Only live duties consume products. Check every raw target here, even
when it leaves the table. The graph pass checks all initial states. -/
def rows (c : ConfinedContext) (j : JudgedQ) (v : V) (next : List V) : List Duty → List Dead → Bool
  | [], [] => true
  | .initial _ :: ds, xs => rows c j v next ds xs
  | .invariant p :: ds, xs => said (j.now p v) &&
      (legal.steps c.base v).all (fun w => said (j.now p w)) && rows c j v next ds xs
  | .step p :: ds, xs => (legal.steps c.base v).all (fun w => w.same v || said (j.over p ⟨v, w⟩)) &&
      rows c j v next ds xs
  | .live p :: ds, d :: xs => match p.plain with
    | .always f => j.answered p v && c.suffixRowWith (j.about p) f d v next && rows c j v next ds xs
    | _ => false
  | _, _ => false

def graphs (c : ConfinedContext) (j : JudgedQ) : List Duty → List Dead → Bool
  | [], [] => true
  | .initial p :: ds, xs | .invariant p :: ds, xs =>
      c.base.starts.all (fun v => said (j.now p v)) && graphs c j ds xs
  | .step _ :: ds, xs => graphs c j ds xs
  | .live p :: ds, d :: xs => match p.plain with
    | .always f => c.suffixGraph (j.about p) f d && graphs c j ds xs
    | _ => false
  | _, _ => false

private theorem every {q : V → Bool} : ∀ {t : Tree}, (∀ v, t.Mem v → q v = true) → t.every q = true
  | .leaf, _ => rfl
  | .node _ _ _, h => EachState.node (every fun v m => h v (.inl m))
      (h _ (.inr (.inl rfl))) (every fun v m => h v (.inr (.inr m)))

private theorem owes {c : ConfinedContext} {j all} : ∀ {ds xs},
    (∀ v, Tree.Mem v all → rows c j v (onward c.context v) ds xs = true) → graphs c j ds xs = true →
    c.owesAll j all ds xs = true := by
  intro ds
  induction ds with
  | nil => intro xs h g; cases xs <;> exact g
  | cons duty ds ih =>
    intro xs h g
    cases duty with
    | initial p =>
      simp only [rows, graphs, ConfinedContext.owesAll, ConfinedContext.owes, Bool.and_eq_true] at h g ⊢
      exact ⟨g.1, ih h g.2⟩
    | invariant p =>
      simp only [rows, graphs, ConfinedContext.owesAll, ConfinedContext.owes, Bool.and_eq_true] at h g ⊢
      refine ⟨⟨g.1, every fun v m => ?_⟩, ih (fun v m => (h v m).2) g.2⟩
      exact Bool.and_eq_true _ _ |>.mpr ⟨(h v m).1.1, List.all_eq_true.mpr fun w e =>
        (Bool.or_eq_true _ _).mpr (.inr (List.all_eq_true.mp (h v m).1.2 w e))⟩
    | step p =>
      simp only [rows, graphs, ConfinedContext.owesAll, ConfinedContext.owes, Bool.and_eq_true] at h g ⊢
      exact ⟨every fun v m => (h v m).1, ih (fun v m => (h v m).2) g⟩
    | live p =>
      rcases xs with _ | ⟨d, xs⟩
      · cases g
      unfold graphs at g
      split at g <;> try cases g
      rename_i f e
      simp only [rows, e, Bool.and_eq_true] at h
      simp only [Bool.and_eq_true] at g
      simp only [ConfinedContext.owesAll, ConfinedContext.always, e, Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨⟨every fun v m => (h v m).1.1, Or.inl ⟨every fun v m => (h v m).1.2, g.1⟩⟩,
        ih (fun v m => (h v m).2) g.2⟩

def rowWith (c : ConfinedContext) (k : Occurrence) (p : KeptQ) (v : V) (next : List V) : Bool :=
  (c.at_ k).any fun j => c.fairness.answered v &&
    (p.ways.find v).any (leadsQWith c p.ways v next) &&
    (if StabilityQ.applies j p then StabilityQ.row c j p.ways v next else rows c j v next j.duties p.dead)

def row (c : ConfinedContext) (k : Occurrence) (p : KeptQ) (v : V) : Bool :=
  rowWith c k p v (onward c.context v)

def rest (c : ConfinedContext) (k : Occurrence) (p : KeptQ) : Bool :=
  (c.at_ k).any fun j => c.base.starts.any (admitted c.context none) &&
    (StabilityQ.applies j p || graphs c j j.duties p.dead)

private theorem graphs_append {c j ds es xs ys}
    (left : graphs c j ds xs = true) (right : graphs c j es ys = true) :
    graphs c j (ds ++ es) (xs ++ ys) = true := by
  induction ds generalizing xs with
  | nil => cases xs with
    | nil => exact right
    | cons => cases left
  | cons d ds ih =>
    cases d with
    | initial p | invariant p =>
      simp only [List.cons_append, graphs, Bool.and_eq_true] at left ⊢
      exact ⟨left.1, ih left.2⟩
    | step => exact ih left
    | live p =>
      cases xs with
      | nil => cases left
      | cons x xs =>
        unfold graphs at left
        split at left <;> try contradiction
        rename_i f e
        simp only [List.cons_append, graphs, e, Bool.and_eq_true] at left ⊢
        exact ⟨left.1, ih left.2⟩

/-- Reduce the two halves in separate declarations. Only live duties
consume a product, so the two lists need different cut positions. -/
def portion (first : Bool) (c : ConfinedContext) (k : Occurrence) (p : KeptQ) : Bool :=
  (c.at_ k).any fun j =>
    let i := j.duties.length / 2
    let left := j.duties.take i
    let n := left.countP fun d => d matches .live _
    if first then c.base.starts.any (admitted c.context none) && (StabilityQ.applies j p || graphs c j left (p.dead.take n))
    else StabilityQ.applies j p || graphs c j (j.duties.drop i) (p.dead.drop n)

theorem rest_halves {c k p} (l : portion true c k p = true) (r : portion false c k p = true) :
    rest c k p = true := by
  cases e : c.at_ k with
  | none => simp [portion, e] at l
  | some j =>
    simp only [portion, rest, e, Option.any_some, Bool.false_eq_true, ite_false, ite_true, Bool.and_eq_true] at l r ⊢
    cases mode : StabilityQ.applies j p <;> simp only [mode, Bool.true_or, Bool.false_or] at l r ⊢
    · exact ⟨l.1, by simpa only [List.take_append_drop] using graphs_append l.2 r⟩
    · exact l

end SuffixQ

open SuffixQ in
theorem SuffixQ.checked {c k p all} (h : EachState (row c k p) all) (g : rest c k p = true) :
    provesQ c k all p = true := by
  have atState := fun v (m : all.Mem v) => Tree.every_mem h m
  cases e : c.at_ k with
  | none => simp [rest, e] at g
  | some j =>
    simp only [row, rowWith, rest, e, Option.any_some, Bool.and_eq_true] at g atState
    simp only [provesQ, e, Bool.and_eq_true, closesQ]
    refine ⟨⟨⟨g.1, every fun v m => (atState v m).1.1⟩, every fun v m => (atState v m).1.2⟩,
      ?_⟩
    cases mode : StabilityQ.applies j p <;> simp only [mode, Bool.false_or, Bool.false_eq_true, ite_false,
      ite_true] at g atState ⊢
    · exact owes (fun v m => (atState v m).2) g.2
    · exact every fun v m => (atState v m).2

end F0.V11
