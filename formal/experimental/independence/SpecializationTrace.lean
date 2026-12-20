import SpecializationTree

/-! From source derivations to the checker recording contract. The write
sequence comes from Derives, independently of production. In particular a
flattened suffix stamps the join but produces no diagnostic expression visit. -/
namespace Independence.Body
open Surface

set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

def Event.writes (k : String) (u : Nat) : Event → History
  | .read p x => [(k,.resolve u p x)]
  | .suffix sp t => [(k,.stamp u sp t)]
  | .value sp t m => [(k,.stamp u sp t)] ++
      (m.map fun w => (k,Write.narrow u sp w)).toList

def writes (k : String) (u : Nat) (xs : List Event) := xs.flatMap (Event.writes k u)

variable {s z : Check.St} {k j : String} {events : List Event}

theorem Event.effect (event : Event) (s : Check.St) (j : String) :
    (event.apply j s).cur = s.cur ∧
    Same k (event.apply j s) (replay s (event.writes j s.cur)) := by
  cases event with
  | read => exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩
  | suffix sp t =>
    simp only [apply,stamp,writes,replay,List.foldl_cons,List.foldl_nil,
      Write.apply,Check.St.recordSuffix,Bool.true_or,↓reduceIte]
    cases h : s.monoTy.get? (j,s.cur,sp.lo,sp.hi) with
    | none => exact ⟨rfl,.refl _ _⟩
    | some old =>
      dsimp only
      cases (old != t) <;> exact ⟨rfl,.refl _ _⟩
  | value sp t m =>
    cases m <;>
      simp only [apply,visit,adjust,narrow,stamp,writes,replay,Option.map,Option.toList,
        List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil,
        Write.apply,Check.St.recordSuffix,Bool.true_or,↓reduceIte] <;>
      cases h : s.monoTy.get? (j,s.cur,sp.lo,sp.hi)
    all_goals try (dsimp only; rename_i old; cases (old != t))
    all_goals exact ⟨rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl⟩

private theorem congruent (eq : Same k s z) (xs : History) : Same k (replay s xs) (replay z xs) := by
  induction xs generalizing s z with
  | nil => exact eq
  | cons e es ih =>
    obtain ⟨owner,w⟩ := e
    apply ih
    by_cases ownerEq : owner = k
    · subst owner
      exact w.own eq
    exact (w.foreign ownerEq _).trans (eq.trans (w.foreign ownerEq _).symm)

theorem run_effect (xs : List Event) (s : Check.St) (j : String) :
    (run j s xs).cur = s.cur ∧ Same k (run j s xs) (replay s (writes j s.cur xs)) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,.refl _ _⟩
  | cons x xs ih =>
    obtain ⟨unit,step⟩ := x.effect (k := k) s j
    obtain ⟨cur,next⟩ := ih (x.apply j s)
    rw [unit] at next
    simp only [writes,List.flatMap_cons,replay,List.foldl_append]
    exact ⟨cur.trans unit,next.trans (congruent step (writes j s.cur xs))⟩

theorem run_foreign (ne : j ≠ k) (s : Check.St) (xs : List Event) :
    Same k (run j s xs) s := by
  refine (run_effect xs s j).2.trans ?_
  have p := project k (writes j s.cur xs) (.refl _ s)
  have empty : owned k (writes j s.cur xs) = [] := by
    rw [owned,List.filter_eq_nil_iff]
    intro e h
    obtain ⟨x,_,m⟩ := List.mem_flatMap.mp h
    cases x with
    | value sp t o => cases o <;> simp [Event.writes] at m <;> rcases m with rfl | rfl <;> simp [ne]
    | _ => simp [Event.writes] at m; subst e; simp [ne]
  rw [empty] at p
  exact p

end Independence.Body
