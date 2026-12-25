import V11Refine
import V11StepCert

/-!
# Certificates for refinement maps

The kernel checks a request that fails after a trace, or that every request holds on a set of states. The
set is one that already covers every state within the constraints (`insideC`, `inside`), or an invariant
does (`Refined.holds_within`). So the requests are a third check beside a proof of `SafeS`, and that proof
is used as it stands.

No statement depends on this file. `V11Refine` has what the results mean.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)

/-! ## Every request holds -/

def Refined.opened (r : Refined) (v : V) : Bool :=
  match r.opens v with | .ok true => true | _ => false

theorem Refined.opened_iff {r : Refined} {v} : r.opened v = true ↔ r.opens v = .ok true := by
  unfold Refined.opened
  split <;> simp_all

/-- Every raw start maps to a start of the spec, for every request. -/
def opensAll (c : RefineContext) : Bool :=
  c.refined.all fun r => c.steps.context.base.starts.all r.opened

/-- The step from an image `a` with the steps `ws` of the spec. A target in `all` is looked at there, so
only its image is computed here. -/
def Refined.follows (r : Refined) (all : Tree) (a : V) (ws : List V) (w : V) : Bool :=
  match r.imageOf w with
  | .ok b => (a.same b || mem b ws) && (all.has w || match r.after b with | .ok _ => true | _ => false)
  | _ => false

/-- The map and the spec answer at `v`, and every raw step from it is one that the request allows. -/
def Refined.goodAt (r : Refined) (p : Program) (all : Tree) (v : V) : Bool :=
  match r.look v with
  | .ok (a, ws) => match p.look v with
    | .ok (us, _) => us.all (r.follows all a ws)
    | _ => false
  | _ => false

def goodR (c : RefineContext) (all : Tree) (v : V) : Bool :=
  c.refined.all (·.goodAt c.steps.context.base all v)

/-- One subtree of states is a unit of work, as in `Clean`. -/
def Refines (c : RefineContext) (all t : Tree) : Prop := t.every (goodR c all) = true

theorem Refines.node {c all l v r} (a : Refines c all l) (b : goodR c all v = true)
    (d : Refines c all r) : Refines c all (.node l v r) := by
  simp only [Refines, Tree.every] at *
  simp only [a, b, d, Bool.and_self]

/-- For a proof by induction: `I` holds within the constraints, and the request holds from it. -/
theorem Refined.holds_within {r : Refined} {s : StepContext} (I : V → Prop)
    (inside : ∀ v, s.context.Within v → I v)
    (starts : ∀ v ∈ s.context.base.starts, r.opens v = .ok true)
    (states : ∀ v, I v → ∃ seen, r.look v = .ok seen)
    (step : ∀ v, I v → ∀ w ∈ s.context.base.edges v, r.moves ⟨v, w⟩ = .ok true) : r.Holds s :=
  ⟨starts, fun v h => states v (inside v h), fun e t => step e.source (inside _ t.inside) e.target t.raw⟩

theorem Refined.goodAt_look {r : Refined} {p all v} (h : r.goodAt p all v = true) :
    ∃ seen, r.look v = .ok seen := by
  unfold Refined.goodAt at h
  split at h
  · exact ⟨_, by assumption⟩
  · cases h

theorem Refined.goodAt_moves {r : Refined} {p : Program} {all v} (h : r.goodAt p all v = true)
    (seen : ∀ w, all.has w = true → ∃ x, r.look w = .ok x) :
    ∀ w ∈ p.edges v, r.moves ⟨v, w⟩ = .ok true := by
  intro w m
  unfold Refined.goodAt at h
  split at h
  · rename_i a ws source
    split at h
    · rename_i us _ e
      simp only [Program.edges, e, mem_dedup] at m
      have k := List.all_eq_true.mp h w m
      unfold Refined.follows at k
      split at k
      · rename_i b image
        simp only [Bool.and_eq_true] at k
        have target : ∃ xs, r.look w = .ok (b, xs) := by
          rcases Bool.or_eq_true _ _ |>.mp k.2 with known | runs
          · obtain ⟨⟨b', xs⟩, l⟩ := seen w known
            cases image.symm.trans (Refined.look_ok.mp l).1
            exact ⟨xs, l⟩
          · split at runs
            · rename_i xs after
              exact ⟨xs, Refined.look_ok.mpr ⟨image, after⟩⟩
            · cases runs
        obtain ⟨xs, l⟩ := target
        simp only [Refined.moves, source, l, k.1]
      · cases k
    · cases h
  · cases h

theorem holds_tree {c : RefineContext} {all : Tree}
    (inside : ∀ v, c.steps.context.Within v → all.Mem v) (first : opensAll c = true)
    (body : Refines c all all) : ∀ r ∈ c.refined, r.Holds c.steps := by
  intro r hr
  have at_ : ∀ v, all.Mem v → r.goodAt c.steps.context.base all v = true := fun v h =>
    List.all_eq_true.mp (Tree.every_mem body h) r hr
  refine Refined.holds_within all.Mem inside (fun v hv => ?_) (fun v h => Refined.goodAt_look (at_ v h))
    fun v h => Refined.goodAt_moves (at_ v h) fun w k => Refined.goodAt_look (at_ w (Tree.mem_of_has k))
  exact Refined.opened_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp first r hr) v hv)

/-! ## A request fails -/

def RefineContext.quietly (c : RefineContext) : List V → Bool
  | [] => true
  | [v] => match c.opens v with | .ok none => true | _ => false
  | w :: v :: rest => (match c.moves ⟨v, w⟩ with | .ok none => true | _ => false) && c.quietly (v :: rest)

theorem RefineContext.quietly_sound {c : RefineContext} : ∀ {tr}, c.quietly tr = true → c.quiet tr
  | [], _ => trivial
  | [v], h => by
    unfold RefineContext.quietly at h
    split at h
    · assumption
    · cases h
  | w :: v :: rest, h => by
    simp only [RefineContext.quietly, Bool.and_eq_true] at h
    refine ⟨?_, RefineContext.quietly_sound h.2⟩
    have k := h.1
    split at k
    · assumption
    · cases k

/-- Checks a trace, last state first, that ends where a request fails. -/
def brokenR (c : RefineContext) (tr : List V) (f : RefineFailure) : Bool :=
  match tr, f with
  | [v], .start k =>
    mem v c.steps.context.base.starts &&
      (match c.steps.context.lets none v with | .ok _ => true | _ => false) &&
      c.steps.context.base.sound v &&
      match c.opens v with | .ok (some j) => decide (j = k) | _ => false
  | w :: v :: before, .step k =>
    legal c.steps.context.base (v :: before) && c.steps.context.passes (v :: before) &&
      c.steps.quietly (v :: before) && c.quietly (v :: before) &&
      mem w (legal.steps c.steps.context.base v) && settles c.steps.context ⟨v, w⟩ &&
      c.steps.keeps v w &&
      match c.moves ⟨v, w⟩ with | .ok (some j) => decide (j = k) | _ => false
  | _, _ => false

theorem brokenR_sound {c : RefineContext} {tr f} (h : brokenR c tr f = true) : c.Violation tr f := by
  unfold brokenR at h
  split at h
  · rename_i v k
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨a, b⟩, d⟩, e⟩ := h
    refine ⟨mem_iff.mp a, ?_, d, ?_⟩
    · split at b
      · exact ⟨_, by assumption⟩
      · cases b
    · split at e
      · rename_i j opens
        rw [opens, of_decide_eq_true e]
      · cases e
  · rename_i w v before k
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨a, b⟩, d⟩, e⟩, i⟩, j⟩, l⟩, n⟩ := h
    obtain ⟨path, clean⟩ := legal_sound a
    refine ⟨path, b, clean, StepContext.quietly_sound d, RefineContext.quietly_sound e, mem_steps i,
      settles_sound j, StepContext.keeps_iff.mp l, ?_⟩
    split at n
    · rename_i j moves
      rw [moves, of_decide_eq_true n]
    · cases n
  · cases h

/-! ## Results about the source -/

def refineFree (g : Graph) (m : String) : Bool :=
  match requests g m with | .ok [] => true | _ => false

theorem refineFree_sound {g m} (h : refineFree g m = true) : RefineFree g m := by
  unfold refineFree at h
  split at h
  · assumption
  · cases h

/-- `readR` by its parts, for a proof that does not evaluate a load. -/
theorem readR_of {g m route s xs} (steps : readS g m = .ok s) (all : placed g m route = .ok xs) :
    readR g m route = .ok ⟨s, xs.map fun x => (x.1.request.at_, x.1.standing), xs.filterMap (·.2)⟩ := by
  simp only [readR, steps, all]

theorem safeR {g m route scope c all} (bound : BoundR g m route scope c) (steps : SafeS g m scope)
    (inside : ∀ v, c.steps.context.Within v → all.Mem v) (first : opensAll c = true)
    (body : Refines c all all) : SafeR g m route scope :=
  safeR_of_safeS bound steps (holds_tree inside first body)

/-- The same for a model without constraints and step properties, from the checks alone. -/
theorem closedR {g m route scope c all} (bound : BoundR g m route scope c)
    (free : c.steps.context.constraints = [] ∧ c.steps.properties = [])
    (starts : c.steps.context.base.starts.all all.has = true) (body : Clean c.steps.context.base all all)
    (first : opensAll c = true) (refines : Refines c all all) : SafeR g m route scope := by
  refine safeR bound ⟨c.steps, boundS_of_boundR bound, (StepContext.safe_nil free.2).mpr ?_⟩
    (inside starts body) first refines
  unfold Context.Safe
  rw [free.1]
  exact closed_safe starts body

theorem violationR {g m route scope c tr f} (bound : BoundR g m route scope c)
    (h : brokenR c tr f = true) : ViolationR g m route scope tr f := ⟨c, bound, brokenR_sound h⟩

end F0.V11
