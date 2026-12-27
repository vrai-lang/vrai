import FamilyPath
import V11StepQuote

/-!
# Preservation of prior bindings by guarded insertions

A rule for the existing step judge. The two choice domains are arbitrary.
The premises concern the actual transition and property evaluation, including
the guard and the order of the two states.
-/

namespace F0.V11.Family.MapSteps
open SourceSem (Res)

def state (xs : List V) : V := .con 0 [.list xs]

private def Entries (xs : List V) := ∀ p ∈ xs, ∃ a b, p = pairOf a b

private theorem cons {xs} (a b : V) (h : Entries xs) : Entries (pairOf a b :: xs) := by
  intro p m
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨a,b,rfl⟩
  · exact h p m

private theorem inserted (k v : V) : ∀ {xs}, Entries xs → Entries (put k v xs)
  | [], _ => cons k v (by simp [Entries])
  | p :: xs, h => by
    obtain ⟨a,b,rfl⟩ := h p (by simp)
    have tail : Entries xs := fun q m => h q (List.mem_cons_of_mem _ m)
    have ih := inserted k v tail
    rw [put_cons]
    cases V.cmp k a
    · exact cons k v h
    · exact cons k v tail
    · exact cons a b ih

private theorem present (x : V) : ∀ {xs}, Entries xs → x ∈ keysOf xs → ∃ v, find x xs = some v
  | [], _, m => by cases m
  | p :: xs, h, m => by
    obtain ⟨a,b,rfl⟩ := h p (by simp)
    rw [find_cons]
    split
    · exact ⟨b,rfl⟩
    · rename_i ne
      change x ∈ a :: keysOf xs at m
      exact present x (fun q mq => h q (List.mem_cons_of_mem _ mq)) ((List.mem_cons.mp m).resolve_left ne)

private theorem all_true (f : V → Res V) : ∀ {ks}, (∀ k ∈ ks, f k = .ok (.bool true)) →
    quant true f ks = .ok (.bool true)
  | [], _ => rfl
  | k :: ks, h => by
    rw [quant, h k (by simp)]
    exact all_true f (ks := ks) fun x m => h x (List.mem_cons_of_mem _ m)

def insert (keys values xs : List V) : Run :=
  runs (fun k => runs (fun v =>
    onBool (.ok (.bool (!(find k xs).isSome))) (fun _ => .done [state (put k v xs)] false)
      (fun _ => .done [] false) (.done [] true) .gap) values) keys

private theorem raw {p : Program} {v w} (m : w ∈ p.edges v) :
    ∃ ws b, p.transition v = .done ws b ∧ w ∈ ws := by
  unfold Program.edges at m
  split at m
  · rename_i us _ eq
    unfold Program.look at eq
    cases e : p.transition v with
    | gap => rw [e] at eq; contradiction
    | done ws b =>
      refine ⟨ws,b,rfl,?_⟩
      suffices us = ws by subst us; exact mem_dedup.mp m
      simp only [e] at eq
      repeat' first | contradiction | (cases eq; rfl) | split at eq
  · cases m

private theorem edge {p : Program} {keys values xs : List V} {w}
    (step : p.transition (state xs) = insert keys values xs) (m : w ∈ p.edges (state xs)) :
    ∃ k v, find k xs = none ∧ w = state (put k v xs) := by
  obtain ⟨ws,b,e,hw⟩ := raw m
  rw [step, insert] at e
  obtain ⟨k,_,_,_,ek,mk⟩ := mem_runs e hw
  obtain ⟨v,_,_,_,ev,mv⟩ := mem_runs ek mk
  cases hk : find k xs <;> rw [hk] at ev <;> cases ev
  · exact ⟨k,v,hk,List.mem_singleton.mp mv⟩
  · cases mv

/-- Each property body must return true whenever this key has the same
binding. In particular, a fault or gap cannot discharge the premise. -/
theorem holds (s : StepContext) (keys values : List V) (prop : StepProperty)
    (body : List V → List V → V → Res V)
    (init : s.context.base.starts = [state []])
    (step : ∀ xs, s.context.base.transition (state xs) = insert keys values xs)
    (listed : s.properties = [prop])
    (test : ∀ xs ys, eval s.table.prog budget [] (.call prop.pred [.lit (state xs), .lit (state ys)]) =
      quant true (body xs ys) (keysOf xs))
    (same : ∀ xs ys x v, find x xs = some v → find x ys = some v → body xs ys x = .ok (.bool true)) :
    s.Holds := by
  have shape : ∀ z, s.context.Within z → ∃ xs, z = state xs ∧ Entries xs := by
    intro z hz
    induction hz with
    | start m _ =>
      rw [init] at m
      exact ⟨[], List.mem_singleton.mp m, by simp [Entries]⟩
    | step _ m _ ih =>
      obtain ⟨xs,rfl,h⟩ := ih
      obtain ⟨k,v,_,rfl⟩ := edge (step xs) m
      exact ⟨_,rfl,inserted k v h⟩
  rintro ⟨z,w⟩ ⟨inside,m⟩
  obtain ⟨xs,rfl,h⟩ := shape z inside
  obtain ⟨k,v,hk,rfl⟩ := edge (step xs) m
  have pass : s.table.holds prop.pred [state xs, state (put k v xs)] = .ok true := by
    have all := test xs (put k v xs)
    rw [all_true _ (ks := keysOf xs) ?_] at all
    · unfold Program.holds
      simp only [List.map_cons, List.map_nil, all]
    intro x hx
    obtain ⟨a,ha⟩ := present x h hx
    have ne : x ≠ k := by rintro rfl; rw [hk] at ha; contradiction
    exact same _ _ _ _ ha (by rw [find_put h, ite_eq_right ne, ha])
  simp [StepContext.judge, listed, Program.scan, pass]

/-- The reduced body of the source quantifier. Both lookups must succeed. -/
def kept (xs ys : List V) (x : V) : Res V :=
  onBool (.ok (.bool (find x ys).isSome)) (fun _ =>
    ((evals (fun | .var 0 => orFault (find x ys) | _ => orFault (find x xs))
      [.var 0, .var 1]).bind (apply .eq)))
    (fun _ => .ok (.bool false)) .fault .gap

theorem kept_true (xs ys : List V) (x v : V) (h : find x xs = some v) (i : find x ys = some v) :
    kept xs ys x = .ok (.bool true) := by
  rw [kept, h, i]
  change Res.ok (V.bool (v.same v)) = _
  rw [same_iff.mpr (rfl : v = v)]

open Lean Elab Term in
/-- Infer the choice domains and the property slot from the loaded model.
The kernel checks their use against the entire transition and property list. -/
elab "map_steps% " path:str model:str : term => do
  let s ← stepContextFile path.getString model.getString
  let p := s.context.base
  let some (.any (.lit (.list keys)) (.any (.lit (.list values)) _)) := nth p.prog.acts p.next
    | throwError "expected two choices"
  let [prop] := s.properties | throwError "expected one step property"
  let ks ← exprToSyntax (toExpr keys)
  let vs ← exprToSyntax (toExpr values)
  let q ← exprToSyntax (toExpr prop)
  elabTerm (← `(MapSteps.holds (steps% $path $model) $ks $vs $q kept
    rfl (fun _ => rfl) rfl (fun _ _ => rfl) kept_true)) none

end F0.V11.Family.MapSteps
