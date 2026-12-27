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

def rows (c : ConfinedContext) (j : JudgedQ) (v : V) : List Duty → List Dead → Bool
  | [], [] => true
  | .live p :: ds, d :: xs => match p.plain with
    | .always f => j.answered p v && (c.product (j.about p) f).beginsAt d.nodes f v && rows c j v ds xs
    | _ => false
  | _, _ => false

def graphs (c : ConfinedContext) (j : JudgedQ) : List Duty → List Dead → Bool
  | [], [] => true
  | .live p :: ds, d :: xs => match p.plain with
    | .always f => c.excludes (j.about p) f d (fun _ => true) && graphs c j ds xs
    | _ => false
  | _, _ => false

private theorem every {q : V → Bool} : ∀ {t : Tree}, (∀ v, t.Mem v → q v = true) → t.every q = true
  | .leaf, _ => rfl
  | .node _ _ _, h => EachState.node (every fun v m => h v (.inl m))
      (h _ (.inr (.inl rfl))) (every fun v m => h v (.inr (.inr m)))

private theorem owes {c : ConfinedContext} {j all} : ∀ {ds xs},
    (∀ v, Tree.Mem v all → rows c j v ds xs = true) → graphs c j ds xs = true →
    c.owesAll j all ds xs = true := by
  intro ds
  induction ds with
  | nil => intro xs h g; cases xs <;> exact g
  | cons duty ds ih =>
    intro xs h g
    cases xs with
    | nil => cases duty <;> cases g
    | cons d xs =>
      cases duty <;> try cases g
      rename_i p
      unfold graphs at g
      split at g <;> try cases g
      rename_i f e
      simp only [rows, e, Bool.and_eq_true] at h
      simp only [ConfinedContext.excludes, Bool.and_eq_true] at g
      simp only [ConfinedContext.owesAll, ConfinedContext.always, e, ConfinedContext.excludes,
        Bool.and_eq_true, Bool.or_eq_true]
      exact ⟨⟨every fun v m => (h v m).1.1, Or.inl ⟨⟨every fun v m => (h v m).1.2, g.1.1.2⟩, g.1.2⟩⟩,
        ih (fun v m => (h v m).2) g.2⟩

def row (c : ConfinedContext) (k : Occurrence) (p : KeptQ) (v : V) : Bool :=
  (c.at_ k).any fun j => c.fairness.answered v && Recurrence.route c p.ways v && rows c j v j.duties p.dead

def rest (c : ConfinedContext) (k : Occurrence) (p : KeptQ) : Bool :=
  (c.at_ k).any fun j => c.base.starts.any (admitted c.context none) && graphs c j j.duties p.dead

end SuffixQ

open SuffixQ in
theorem SuffixQ.checked {c k p all} (h : EachState (row c k p) all) (g : rest c k p = true) :
    provesQ c k all p = true := by
  have atState := fun v (m : all.Mem v) => Tree.every_mem h m
  cases e : c.at_ k with
  | none => simp [rest, e] at g
  | some j =>
    simp only [row, rest, e, Option.any_some, Bool.and_eq_true] at g atState
    simp only [provesQ, e, Bool.and_eq_true, closesQ]
    exact ⟨⟨⟨g.1, every fun v m => (atState v m).1.1⟩, every fun v m => (atState v m).1.2⟩,
      owes (fun v m => (atState v m).2) g.2⟩

end F0.V11
