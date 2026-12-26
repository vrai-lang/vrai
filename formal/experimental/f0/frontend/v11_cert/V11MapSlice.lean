import V11RefineFast

/-!
# One replay of an unconstrained closure and its maps

The certificate is the usual tree and slots. Evaluate the model once per
source state. Check its raw successors against the slots, the step properties
and each request before moving on. Every target therefore has its own checked
spec answer somewhere in this same tree. That last argument would be wrong
under a constraint, where raw successors can be missing from the table.
-/

namespace F0.V11.FastR

def follows (r : Refined) (a : V) (xs : List V) (w : V) : Bool :=
  match r.imageOf w with
  | .ok b => a.same b || mem b xs
  | _ => false

def simulates (v : V) (ws : List V) (r : Refined) : Bool :=
  match r.look v with
  | .ok (a, xs) => ws.all (follows r a xs)
  | _ => false

def step (c : RefineContext) (all : Tree) (v : V) (ns : List Nat) : Bool :=
  match c.steps.context.base.look v with
  | .ok (ws, none) =>
    Fast.hits all ws ns && ws.all (c.steps.keeps v) && c.refined.all (simulates v ws)
  | _ => false

def Stepped (c : RefineContext) (all : Tree) (v : V) : Prop :=
  ∃ ws, c.steps.context.base.look v = .ok (ws, none) ∧
    (∀ w ∈ ws, all.Mem w) ∧ ws.all (c.steps.keeps v) = true ∧
    c.refined.all (simulates v ws) = true

theorem step_sound {c all v ns} (ok : step c all v ns = true) : Stepped c all v := by
  unfold step at ok
  split at ok
  · rename_i ws e
    simp only [Bool.and_eq_true] at ok
    exact ⟨ws, e, Fast.mem_hits ok.1.1, ok.1.2, ok.2⟩
  · cases ok

def cover (c : RefineContext) (all : Tree) : Tree → Fast.Slots → Bool
  | .leaf, .leaf => true
  | .node l v r, .node a ns b => cover c all l a && (step c all v ns && cover c all r b)
  | _, _ => false

def Covered (c : RefineContext) (all t : Tree) : Prop :=
  ∀ v, t.Mem v → Stepped c all v

theorem Covered.node {c all l v r} (a : Covered c all l) (b : Stepped c all v)
    (d : Covered c all r) : Covered c all (.node l v r) := by
  intro w m
  rcases m with m | rfl | m
  · exact a w m
  · exact b
  · exact d w m

theorem covered {c all} : ∀ {t s}, cover c all t s = true → Covered c all t
  | .leaf, _, _ => fun _ m => m.elim
  | .node _ _ _, .leaf, h => by cases h
  | .node l w r, .node a ns b, h => by
    simp only [cover, Bool.and_eq_true] at h
    exact Covered.node (covered h.1) (step_sound h.2.1) (covered h.2.2)

theorem Covered.states {c all t} (h : Covered c all t) : Fast.Covered c.steps.context.base all t := by
  intro v m
  obtain ⟨ws, e, inside, _⟩ := h v m
  exact ⟨ws, e, inside⟩

private theorem every {f : V → Bool} : ∀ {t : Tree}, (∀ v, t.Mem v → f v = true) → t.every f = true
  | .leaf, _ => rfl
  | .node l v r, h => by
    simp only [Tree.every, Bool.and_eq_true]
    exact ⟨every (t := l) fun w m => h w (.inl m), h v (.inr (.inl rfl)),
      every (t := r) fun w m => h w (.inr (.inr m))⟩

theorem Covered.held {c all t} (h : Covered c all t) : Held c.steps t := by
  apply every
  intro v m
  obtain ⟨ws, e, _, steps, _⟩ := h v m
  simp only [StepContext.heldAt, e, steps]

theorem Covered.maps {c all} (h : Covered c all all) : Refines c all all := by
  apply every
  intro v m
  obtain ⟨ws, e, inside, _, maps⟩ := h v m
  refine List.all_eq_true.mpr fun r hr => ?_
  have sim := List.all_eq_true.mp maps r hr
  unfold simulates at sim
  split at sim
  · rename_i a xs look
    simp only [Refined.goodAt, look, e]
    refine List.all_eq_true.mpr fun w mw => ?_
    have move := List.all_eq_true.mp sim w mw
    -- Get the target answer from its own row, for this same request.
    obtain ⟨_, _, _, _, targets⟩ := h w (inside w mw)
    have seen := List.all_eq_true.mp targets r hr
    unfold simulates at seen
    split at seen
    · rename_i b ys target
      obtain ⟨image, after⟩ := Refined.look_ok.mp target
      simp only [follows, image] at move
      simp [Refined.follows, image, after, move]
    · cases seen
  · cases sim

theorem safe {g m route scope c all ns} (bound : BoundR g m route scope c)
    (free : c.steps.context.constraints = [])
    (starts : Fast.hits all c.steps.context.base.starts ns = true)
    (body : Covered c all all) (first : opensAll c = true) : SafeR g m route scope :=
  Fast.safeR bound free starts body.states body.held first body.maps

open Lean Elab Command in
elab "slicem " path:str at_:str : command => do
  let k : Fast.Kind := { Fast.states with
    space := `F0.V11.FastR, claim := ``Stepped, check := ``step, sound := ``step_sound
    context := [mkConst `mapped] }
  k.slice path.getString at_.getString

end F0.V11.FastR
