import V11RefineFast

/-!
# Replay a closure and its maps in one pass

A row stores a state and its proposed image for each requested map. The
kernel checks these images against the source and checks the spec at each.
A raw successor must be a row of this same table. Its proposed images can
therefore be used on the incoming edge, even when several rows contain the
same state. This argument does not apply under a constraint, where a raw
successor can be missing.
-/

namespace F0.V11.FastR

inductive Rows where
  | leaf
  | node (l : Rows) (v : V) (images : List V) (r : Rows)

def Rows.states : Rows → Tree
  | .leaf => .leaf
  | .node l v _ r => .node l.states v r.states

def Rows.Has (v : V) (bs : List V) : Rows → Prop
  | .leaf => False
  | .node l w cs r => l.Has v bs ∨ (v = w ∧ bs = cs) ∨ r.Has v bs

theorem Rows.mem {v bs} : ∀ {t : Rows}, t.Has v bs → t.states.Mem v
  | .leaf, m => m.elim
  | .node _ _ _ _, m => by
    rcases m with m | m | m
    · exact .inl (mem m)
    · exact .inr (.inl m.1)
    · exact .inr (.inr (mem m))

theorem Rows.images {v} : ∀ {t : Rows}, t.states.Mem v → ∃ bs, t.Has v bs
  | .leaf, m => m.elim
  | .node l _ cs r, m => by
    rcases m with m | m | m
    · obtain ⟨bs, h⟩ := images (t := l) m
      exact ⟨bs, .inl h⟩
    · exact ⟨cs, .inr (.inl ⟨m, rfl⟩)⟩
    · obtain ⟨bs, h⟩ := images (t := r) m
      exact ⟨bs, .inr (.inr h)⟩

/-- The same paths as in Fast.fetch, returning the images only after
comparing the actual successor with the stored state. -/
def lookup (w : V) : Rows → Nat → Option (List V)
  | .leaf, _ => none
  | .node l v bs r, n =>
    if Nat.beq n 1 then if w.same v then some bs else none
    else if Nat.beq (Nat.mod n 2) 0 then lookup w l (Nat.div n 2) else lookup w r (Nat.div n 2)

theorem lookup_mem {w bs} : ∀ {t n}, lookup w t n = some bs → t.Has w bs
  | .leaf, _, h => by cases h
  | .node _ _ _ _, _, h => by
    unfold lookup at h
    split at h
    · split at h
      · rename_i e
        exact .inr (.inl ⟨same_iff.mp e, (Option.some.inj h).symm⟩)
      · cases h
    · split at h
      · exact .inl (lookup_mem h)
      · exact .inr (.inr (lookup_mem h))

def targets (all : Rows) : List V → List Nat → Option (List (List V))
  | [], [] => some []
  | w :: ws, n :: ns => match lookup w all n, targets all ws ns with
    | some bs, some ts => some (bs :: ts)
    | _, _ => none
  | _, _ => none

theorem targets_mem {all} : ∀ {ws ns ts}, targets all ws ns = some ts →
    ∀ w ∈ ws, ∃ bs ∈ ts, all.Has w bs
  | [], _, _, _, _, m => by cases m
  | _ :: _, [], _, h, _, _ => by cases h
  | x :: xs, n :: ns, ts, h, w, m => by
    unfold targets at h
    split at h
    · rename_i bs ds e d
      cases h
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_, List.mem_cons_self, lookup_mem e⟩
      · obtain ⟨bs, ht, ha⟩ := targets_mem d w m
        exact ⟨bs, List.mem_cons_of_mem _ ht, ha⟩
    · cases h

def follows (i : Nat) (a : V) (xs bs : List V) : Bool :=
  match bs[i]? with
  | some b => a.same b || mem b xs
  | none => false

def simulates (v : V) (bs : List V) (ts : List (List V)) (q : Refined × Nat) : Bool :=
  match q.1.look v, bs[q.2]? with
  | .ok (a, xs), some b => b.same a && ts.all (follows q.2 a xs)
  | _, _ => false

theorem seen {v bs ts r i} (ok : simulates v bs ts (r, i) = true) :
    ∃ a xs, r.look v = .ok (a, xs) ∧ bs[i]? = some a ∧ ts.all (follows i a xs) = true := by
  unfold simulates at ok
  split at ok
  · rename_i a xs b e d
    simp only [Bool.and_eq_true] at ok
    obtain ⟨eq, keep⟩ := ok
    cases same_iff.mp eq
    exact ⟨_, _, e, d, keep⟩
  · cases ok

def step (c : RefineContext) (all : Rows) (v : V) (bs : List V) (ns : List Nat) : Bool :=
  match c.steps.context.base.look v with
  | .ok (ws, none) => match targets all ws ns with
    | some ts => ws.all (c.steps.keeps v) && c.refined.zipIdx.all (simulates v bs ts)
    | none => false
  | _ => false

def Stepped (c : RefineContext) (all : Rows) (v : V) (bs : List V) : Prop :=
  ∃ ws ts, c.steps.context.base.look v = .ok (ws, none) ∧
    (∀ w ∈ ws, ∃ ds ∈ ts, all.Has w ds) ∧ ws.all (c.steps.keeps v) = true ∧
    c.refined.zipIdx.all (simulates v bs ts) = true

theorem step_sound {c all v bs ns} (ok : step c all v bs ns = true) : Stepped c all v bs := by
  unfold step at ok
  split at ok
  · rename_i ws e
    split at ok
    · rename_i ts d
      simp only [Bool.and_eq_true] at ok
      exact ⟨ws, ts, e, targets_mem d, ok⟩
    · cases ok
  · cases ok

def cover (c : RefineContext) (all : Rows) : Rows → Fast.Slots → Bool
  | .leaf, .leaf => true
  | .node l v bs r, .node a ns b => cover c all l a && (step c all v bs ns && cover c all r b)
  | _, _ => false

def Covered (c : RefineContext) (all t : Rows) : Prop :=
  ∀ v bs, t.Has v bs → Stepped c all v bs

theorem Covered.node {c all l v bs r} (a : Covered c all l) (b : Stepped c all v bs)
    (d : Covered c all r) : Covered c all (.node l v bs r) := by
  intro w ds m
  rcases m with m | ⟨rfl, rfl⟩ | m
  · exact a w ds m
  · exact b
  · exact d w ds m

theorem covered {c all} : ∀ {t s}, cover c all t s = true → Covered c all t
  | .leaf, _, _ => fun _ _ m => m.elim
  | .node .., .leaf, h => by cases h
  | .node l w bs r, .node a ns b, h => by
    simp only [cover, Bool.and_eq_true] at h
    exact Covered.node (covered h.1) (step_sound h.2.1) (covered h.2.2)

theorem Covered.states {c all t} (h : Covered c all t) :
    Fast.Covered c.steps.context.base all.states t.states := by
  intro v m
  obtain ⟨bs, p⟩ := Rows.images m
  obtain ⟨ws, _, e, inside, _⟩ := h v bs p
  refine ⟨ws, e, fun w mw => ?_⟩
  obtain ⟨_, _, d⟩ := inside w mw
  exact Rows.mem d

private theorem every {f : V → Bool} : ∀ {t : Tree}, (∀ v, t.Mem v → f v = true) → t.every f = true
  | .leaf, _ => rfl
  | .node l v r, h => by
    simp only [Tree.every, Bool.and_eq_true]
    exact ⟨every (t := l) fun w m => h w (.inl m), h v (.inr (.inl rfl)),
      every (t := r) fun w m => h w (.inr (.inr m))⟩

theorem Covered.held {c all t} (h : Covered c all t) : Held c.steps t.states := by
  apply every
  intro v m
  obtain ⟨bs, p⟩ := Rows.images m
  obtain ⟨ws, _, e, _, steps, _⟩ := h v bs p
  simp only [StepContext.heldAt, e, steps]

theorem Covered.maps {c all} (h : Covered c all all) : Refines c all.states all.states := by
  apply every
  intro v m
  obtain ⟨bs, p⟩ := Rows.images m
  obtain ⟨ws, ts, e, inside, _, maps⟩ := h v bs p
  refine List.all_eq_true.mpr fun r hr => ?_
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  have index : (r, i) ∈ c.refined.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hi
  obtain ⟨a, xs, look, _, sim⟩ := seen (List.all_eq_true.mp maps _ index)
  simp only [Refined.goodAt, look, e]
  refine List.all_eq_true.mpr fun w mw => ?_
  obtain ⟨ds, member, row⟩ := inside w mw
  have move := List.all_eq_true.mp sim ds member
  obtain ⟨_, _, _, _, _, checked⟩ := h w ds row
  obtain ⟨b, _, target, img, _⟩ := seen (List.all_eq_true.mp checked _ index)
  obtain ⟨image, after⟩ := Refined.look_ok.mp target
  simp only [follows, img] at move
  simp [Refined.follows, image, after, move]

theorem Covered.projected {c all t} (body : Covered c all all) (same : all.states = t) :
    Fast.Covered c.steps.context.base t t := by
  subst t
  exact body.states

theorem safe {g m route scope c all t ns} (bound : BoundR g m route scope c)
    (free : c.steps.context.constraints = [])
    (starts : Fast.hits t c.steps.context.base.starts ns = true)
    (body : Covered c all all) (same : all.states = t) (first : opensAll c = true) : SafeR g m route scope := by
  subst t
  exact Fast.safeR bound free starts body.states body.held first body.maps

open Lean Elab Command

def kind (rs : List Refined) : Fast.Kind := { Fast.states with
  space := `F0.V11.FastR, tree := ``Rows, names := ["u", "images"]
  parts := fun v => do
    let bs ← rs.mapM fun r => match r.imageOf v with
      | .ok b => pure b
      | _ => throw "no image for the row"
    return [(mkConst ``V, v.quote), (toTypeExpr (List V), toExpr bs)]
  claim := ``Stepped, check := ``step, sound := ``step_sound
  context := [mkConst `mapped] }

elab "slicem " path:str at_:str : command => do
  (kind []).slice path.getString at_.getString "rows"

end F0.V11.FastR
