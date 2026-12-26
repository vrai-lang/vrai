import V11Grades

/-! Check constrained edges and descent in one pass. Zero still means
outside the constraints, with the usual invariant check. Other slots
must contain the actual successor and give a strict decrease on change. -/

namespace F0.V11.Replay.Graded
open Stabilization

def land (c : Context) (t : Tree) (v : V) (n : Nat) (w : V) (s : Nat) : Bool :=
  if Nat.beq s 0 then outside c (some v) w else
    match Fast.fetch t s with
    | some u => w.same (state u) && (c.steps.isEmpty || admitted c (some v) w) &&
        (decide (height u < n) || w.same v)
    | none => false

def lands (c : Context) (t : Tree) (v : V) (n : Nat) : List V → List Nat → Bool
  | [], [] => true
  | w :: ws, s :: ss => land c t v n w s && lands c t v n ws ss
  | _, _ => false

def step (c : ConfinedContext) (t : Tree) (v : V) (n : Nat) (ns : List Nat) : Bool :=
  admitted c.context none v && match c.base.look v with
    | .ok (ws, none) => lands c.context t v n ws ns &&
        (LocalProgress.idle c.fairness v ||
          (ws.filter (admitted c.context (some v))).any fun w => !w.same v)
    | _ => false

def joint (test : Tree → V → Nat → List Nat → Bool) (row : V → Bool) : Test :=
  fun t u ns => test t (state u) (height u) ns && row (state u)

def together (c : ConfinedContext) (q : Rule) := joint (step c) (Stabilization.row c q)

private theorem sound {r : Rank} {c t v w s}
    (bound : ∀ u, (t : Tree).Mem u → value r (state u) ≤ height u)
    (ok : land c t v (value r v) w s = true) :
    FastC.Lands c (erase t) (some v) w ∧
      (admitted c (some v) w = true → w = v ∨ value r w < value r v) := by
  unfold land at ok
  split at ok
  · have out := outside_sound ok
    refine ⟨.inr out, fun yes => ?_⟩
    have no := admitted_iff.mp yes
    rw [out.1] at no
    cases no
  · split at ok
    · rename_i u h
      simp only [Bool.and_eq_true, Bool.or_eq_true, same_iff, List.isEmpty_iff,
        admitted_iff, decide_eq_true_eq] at ok
      obtain ⟨⟨target, allow⟩, down⟩ := ok
      have m := Fast.mem_fetch h
      refine ⟨.inl ⟨mem_erase.mpr ⟨u, m, target.symm⟩, allow⟩, fun _ => ?_⟩
      rcases down with lt | eq
      · rw [target]
        exact .inr (Nat.lt_of_le_of_lt (bound u m) lt)
      · exact .inl eq
    · cases ok

private theorem each {c t v n} : ∀ {ws ns}, lands c t v n ws ns = true →
    ∀ w ∈ ws, ∃ s, land c t v n w s = true
  | [], _, _, _, m => by cases m
  | _ :: _, [], h, _, _ => by cases h
  | _ :: _, s :: _, h, w, m => by
    simp only [lands, Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨s, h.1⟩
    · exact each h.2 w m

private theorem atState {c t v ns r}
    (bound : ∀ u, (t : Tree).Mem u → value r (state u) ≤ height u)
    (ok : step c t v (value r v) ns = true) :
    FairTable.Stepped ⟨c, descends c r⟩ (erase t) v := by
  simp only [step, Bool.and_eq_true] at ok
  have h := ok.2
  split at h
  · rename_i ws raw
    simp only [Bool.and_eq_true] at h
    have edge (w) (m : w ∈ ws) := sound bound (Classical.choose_spec (each h.1 w m))
    refine ⟨⟨admitted_iff.mp ok.1, ws, raw, fun w m => (edge w m).1⟩, ?_⟩
    simp only [legal.steps, raw, descends, Bool.and_eq_true, List.all_eq_true,
      List.mem_filter, Bool.or_eq_true, same_iff, decide_eq_true_eq]
    exact ⟨(Bool.or_eq_true _ _).mp h.2, fun w hw => (edge w hw.1).2 hw.2⟩
  · cases h

theorem split {c q f t} (eq : f = together c q) (body : Covered f t t) :
    ∃ r, FairTable.Covered ⟨c, descends c r⟩ (erase t) (erase t) ∧
      (erase t).every (Stabilization.row c q) = true := by
  subst f
  obtain ⟨r, select, bound⟩ := ranks t
  have result (v) (m : (erase t).Mem v) :
      FairTable.Stepped ⟨c, descends c r⟩ (erase t) v ∧ Stabilization.row c q v = true := by
    obtain ⟨u, hu, e, n⟩ := select v m
    obtain ⟨ns, h⟩ := body u hu
    simp only [together, joint, e, n, Bool.and_eq_true] at h
    exact ⟨atState bound h.1, h.2⟩
  refine ⟨r, fun v m => (result v m).1, ?_⟩
  suffices ∀ s : Tree, (∀ v, s.Mem v → Stabilization.row c q v = true) → s.every (Stabilization.row c q) = true from
    this _ fun v m => (result v m).2
  intro s
  induction s with
  | leaf => intro; rfl
  | node l v a il ia =>
    intro h
    exact EachState.node (il fun w m => h w (.inl m))
      (h v (.inr (.inl rfl))) (ia fun w m => h w (.inr (.inr m)))

open Lean Elab Command

elab "ranktable " path:str file:str : command => do
  let .ok r := Map.ofJson (α := Nat) fromJson? (← fileJson file.getString) | throwError "rank map"
  let k : Fast.Kind := { Fast.states with
    parts := fun v => pure [(mkConst ``V, (tag v (value r v)).quote)] }
  k.table path.getString

end F0.V11.Replay.Graded
