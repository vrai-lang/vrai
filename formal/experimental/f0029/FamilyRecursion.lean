import FamilyLinks

namespace F0029.Family.Decl
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (Header headerKey)

def Safe (out : String → List String) (a : String) : Nat → List String → List String → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => true
  | k + 1, seen, n :: rest =>
    n != a && if seen.contains n then Safe out a k seen rest
      else Safe out a k (n :: seen) (out n ++ rest)


def edges (st : St) (a : String) := st.refs.getD a []

def Acyclic (st : St) : Prop :=
  ∀ a ps t, st.callables.get? a = some (.action ps t) →
    ∃ k, k ≤ checkDepth ∧ Safe (edges st) a k [] (edges st a) = true

private abbrev Work := List String × List String × Bool

theorem mark (st : St) (acyclic : Acyclic st) :
    Check.markRecursion.run st = .ok ((), st) := by
  unfold Check.markRecursion
  rw [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_bind]
  generalize stepEq : (fun (p : String × Callable) (_ : PUnit) => _) = step
  have visit (a : String) (c : Callable) (mem : (a,c) ∈ st.callables.toList) :
      (step (a, c) .unit).run st = .ok (.yield .unit, st) := by
    rw [← stepEq]
    cases c with
    | fn | formula => rfl
    | action ps ret =>
      obtain ⟨k,le,safe⟩ := acyclic a ps ret (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp mem)
      dsimp only
      erw [Std.Legacy.Range.forIn_eq_forIn_range']
      generalize actEq : (fun (_ : Nat) (_ : Work) => _) = act
      have go (fuel start count : Nat) (seen todo : List String) (le : fuel ≤ count)
          (ok : Safe (edges st) a fuel seen todo = true) :
          ∃ done, (forIn (List.range' start count) (seen,todo,false) act).run st =
            .ok ((done,[],true),st) := by
        induction fuel generalizing start count seen todo with
        | zero => contradiction
        | succ f ih =>
          cases count with
          | zero => omega
          | succ size =>
            rw [List.range'_succ,List.forIn_cons,StateT.run_bind]
            cases todo with
            | nil => exact ⟨seen,by rw [← actEq]; rfl⟩
            | cons n ns =>
              simp only [Safe,Bool.and_eq_true,bne_iff_ne] at ok
              rw [← actEq]
              simp only [beq_eq_false_iff_ne.mpr ok.1,Bool.false_eq_true,↓reduceIte]
              cases h : seen.contains n <;>
                simp only [h,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok ⊢
              · rw [actEq]
                exact ih _ _ _ _ (Nat.le_of_succ_le_succ le) ok.2
              · rw [actEq]
                exact ih _ _ _ _ (Nat.le_of_succ_le_succ le) ok.2
      have size : ([:checkDepth] : Std.Legacy.Range).size = checkDepth := by decide
      obtain ⟨done,loop⟩ := go k 0 checkDepth _ _ le safe
      rw [StateT.run_bind,size]
      erw [loop]
      rfl
  have walk (xs : List (String × Callable)) (sub : xs ⊆ st.callables.toList) :
      (forIn xs PUnit.unit step).run st = .ok (.unit, st) := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      obtain ⟨a, c⟩ := p
      rw [List.forIn_cons, StateT.run_bind, visit a c (sub (.head _))]
      exact ih (fun _ h => sub (.tail _ h))
  rw [walk _ (List.Subset.refl _)]
  rfl

/-- Reduce action enumeration to a finite header check. The refs graph
comes from the checked bodies, not the model's path resolution map. -/
theorem acyclic_of_headers {ns id hs s t u} (a : Tables ns id hs s t)
    (same : u.callables = t.callables) (out : String → List String)
    (matchesGraph : edges u = out) (fuel : Nat) (bounded : fuel ≤ checkDepth)
    (checked : hs.all (fun h => Safe out (headerKey h) fuel [] (out (headerKey h))) = true) :
    Acyclic u := by
  intro x ps ret found
  rw [same] at found
  by_cases mem : x ∈ hs.map headerKey
  · obtain ⟨h,hmem,rfl⟩ := List.mem_map.mp mem
    rw [matchesGraph]
    exact ⟨fuel,bounded,List.all_eq_true.mp checked h hmem⟩
  rw [(a.absent x mem).1] at found
  contradiction

theorem recursion_controls :
    Safe (fun | "step" => ["prepare","decide"] | "decide" => ["ok"] | _ => [])
      "step" 4 [] ["prepare","decide"] = true ∧
    Safe (fun | "decide" => ["step"] | _ => [])
      "step" 4 [] ["prepare","decide"] = false ∧
    Safe (fun _ => []) "step" 1 [] ["prepare"] = false := by decide

run_cmd Induction.audit ``mark
run_cmd Induction.audit ``acyclic_of_headers
run_cmd Induction.audit ``recursion_controls

end F0029.Family.Decl
