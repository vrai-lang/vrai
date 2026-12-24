import V11Step
import V11ConstrainCert

/-!
# Certificates for step properties

The kernel checks a failing step after a trace, or that no step from a set of states fails. The set is
one that already covers every state within the constraints, by a closure (`insideC`, `inside`) or by
an invariant (`holds_within`). So the steps are a second check beside a proof of `SafeC`, and that
proof is used as it stands.

No statement depends on this file. `V11Step` has what the results mean.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)

/-! ## Every step holds -/

def StepContext.keeps (s : StepContext) (v w : V) : Bool :=
  match s.judge ⟨v, w⟩ with | .ok none => true | _ => false

theorem StepContext.keeps_iff {s : StepContext} {v w} :
    s.keeps v w = true ↔ s.judge ⟨v, w⟩ = .ok none := by
  unfold StepContext.keeps
  split <;> simp_all

/-- Every raw step from `v` satisfies the properties, wherever it leads. -/
def StepContext.heldAt (s : StepContext) (v : V) : Bool :=
  match s.context.base.look v with | .ok (ws, _) => ws.all (s.keeps v) | _ => false

/-- One subtree of states is a unit of work, as in `Clean`. -/
def Held (s : StepContext) (t : Tree) : Prop := t.every s.heldAt = true

theorem Held.node {s l v r} (a : Held s l) (b : s.heldAt v = true) (c : Held s r) :
    Held s (.node l v r) := by
  simp only [Held, Tree.every] at *
  simp only [a, b, c, Bool.and_self]

theorem StepContext.heldAt_sound {s : StepContext} {v} (h : s.heldAt v = true) :
    ∀ w ∈ s.context.base.edges v, s.judge ⟨v, w⟩ = .ok none := by
  intro w m
  unfold StepContext.heldAt at h
  unfold Program.edges at m
  split at h
  · rename_i ws _ e
    simp only [e, mem_dedup] at m
    exact StepContext.keeps_iff.mp (List.all_eq_true.mp h w m)
  · cases h

/-- For a proof by induction: `I` holds within the constraints, and every step from it is kept. -/
theorem StepContext.holds_within {s : StepContext} (I : V → Prop)
    (inside : ∀ v, s.context.Within v → I v)
    (step : ∀ v, I v → ∀ w ∈ s.context.base.edges v, s.judge ⟨v, w⟩ = .ok none) : s.Holds :=
  fun e t => step e.source (inside _ t.inside) e.target t.raw

theorem StepContext.holds_tree {s : StepContext} {all : Tree}
    (inside : ∀ v, s.context.Within v → all.Mem v) (body : Held s all) : s.Holds :=
  s.holds_within all.Mem inside fun _ m => StepContext.heldAt_sound (Tree.every_mem body m)

/-- A set that `closedC` accepts covers every state within the constraints. -/
theorem insideC {c : Context} {all} (first : startsC c all = true) (body : CleanC c all all) :
    ∀ v, c.Within v → all.Mem v := by
  simp only [startsC, Bool.and_eq_true, List.all_eq_true] at first
  have at_ : ∀ v, all.has v = true → goodC c all v = true := fun v h =>
    Tree.every_mem body (Tree.mem_of_has h)
  have yes : ∀ v, all.has v = true → c.lets none v = .ok true := fun v h => by
    have := at_ v h
    simp only [goodC, Bool.and_eq_true] at this
    exact admitted_iff.mp this.1
  have only : ∀ {from_ w}, lands c all from_ w = true → c.lets from_ w = .ok true →
      all.has w = true := by
    intro from_ w h ok
    rcases lands_sound yes h with h | h
    · exact h.2
    · rw [h.1] at ok; cases ok
  intro v h
  refine Tree.mem_of_has ?_
  induction h with
  | start h ok => exact only (first.2 _ h) ok
  | @step v w _ e ok ih =>
    have := at_ v ih
    simp only [goodC, Bool.and_eq_true] at this
    obtain ⟨_, k⟩ := this
    split at k
    · rename_i ws l
      simp only [Program.edges, l, mem_dedup] at e
      exact only (List.all_eq_true.mp k w e) ok
    · cases k

/-- So does one that `closed_safe` accepts, whatever the constraints. -/
theorem inside {c : Context} {all : Tree} (starts : c.base.starts.all all.has = true)
    (body : Clean c.base all all) : ∀ v, c.Within v → all.Mem v := by
  intro v h
  induction h with
  | start h _ => exact Tree.mem_of_has (List.all_eq_true.mp starts _ h)
  | @step v w _ e _ ih =>
    have g := body.at ih
    unfold good at g
    split at g
    · rename_i ws l
      simp only [Program.edges, l, mem_dedup] at e
      exact Tree.mem_of_has (List.all_eq_true.mp g w e)
    · cases g

/-! ## A step fails -/

def settles (c : Context) (e : Edge) : Bool :=
  (match c.lets (some e.source) e.target with | .ok _ => true | _ => false) && c.base.sound e.target

theorem settles_sound {c : Context} {e} (h : settles c e = true) : c.Settled e := by
  simp only [settles, Bool.and_eq_true] at h
  obtain ⟨a, b⟩ := h
  split at a
  · rename_i r k
    exact ⟨⟨r, k⟩, b⟩
  · cases a

def StepContext.quietly (s : StepContext) : List V → Bool
  | w :: v :: rest => s.keeps v w && s.quietly (v :: rest)
  | _ => true

theorem StepContext.quietly_sound {s : StepContext} : ∀ {tr}, s.quietly tr = true → s.quiet tr
  | [], _ => trivial
  | [_], _ => trivial
  | w :: v :: rest, h => by
    simp only [StepContext.quietly, Bool.and_eq_true] at h
    exact ⟨StepContext.keeps_iff.mp h.1, StepContext.quietly_sound h.2⟩

/-- Checks a trace whose last step fails, last state first. `passes` is asked about the states before
the last one, since the constraints may exclude that one. -/
def brokenS (s : StepContext) (tr : List V) (f : StepFailure) : Bool :=
  match tr with
  | w :: v :: before =>
    legal s.context.base (v :: before) && s.context.passes (v :: before) && s.quietly (v :: before) &&
      mem w (legal.steps s.context.base v) && settles s.context ⟨v, w⟩ &&
      match s.judge ⟨v, w⟩ with | .ok (some g) => decide (g = f) | _ => false
  | _ => false

theorem brokenS_sound {s : StepContext} {tr f} (h : brokenS s tr f = true) : s.Violation tr f := by
  unfold brokenS at h
  split at h
  · rename_i w v before
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, k⟩ := h
    obtain ⟨path, clean⟩ := legal_sound a
    refine ⟨path, b, clean, StepContext.quietly_sound c, mem_steps d, settles_sound e, ?_⟩
    split at k
    · rename_i g j
      rw [j, of_decide_eq_true k]
    · cases k
  · cases h

/-! ## Results about the source -/

/-- `readS` by its parts, for a proof that does not evaluate a load. -/
theorem readS_of {g m c plan fs l q is ks} (states : readC g m = .ok c)
    (p : prepare g m = .ok (plan, fs)) (set : listing plan m = .ok (some l))
    (table : loadWith plan m (l.names.map (FilterKind.step, ·)) = .ok (q, is))
    (number : numbered 0 l.names is = some ks) : readS g m = .ok ⟨c, q, some l, ks⟩ := by
  simp only [readS, states, p, set, table, number]

theorem scan_starts {p : Program} {starts e} :
    ∀ ks, Program.scan { p with starts } e ks = p.scan e ks
  | [] => rfl
  | k :: ks => by simp only [Program.scan, scan_starts ks]; rfl

/-- The properties do not depend on the starts, of the table or of the states. So a proof about the
steps may use placeholders for both. -/
theorem StepContext.judge_starts {c : Context} {q : Program} {l ks a b e} :
    (StepContext.mk { c with base := { c.base with starts := a } } { q with starts := b } l ks).judge e =
      (StepContext.mk c q l ks).judge e := by
  unfold StepContext.judge
  simp only [scan_starts]

def stepFree (g : Graph) (m : String) : Bool :=
  match prepare g m with
  | .ok (p, _) => match listing p m with | .ok none => true | _ => false
  | .error _ => false

theorem stepFree_sound {g m} (h : stepFree g m = true) : StepFree g m := by
  unfold stepFree at h
  split at h
  · rename_i p fs e
    split at h
    · exact ⟨p, fs, e, by assumption⟩
    · cases h
  · cases h

theorem safeS {g m scope s all} (bound : BoundS g m scope s) (states : SafeC g m scope)
    (inside : ∀ v, s.context.Within v → all.Mem v) (steps : Held s all) : SafeS g m scope :=
  safeS_of_safeC bound states (StepContext.holds_tree inside steps)

theorem violationS {g m scope s tr f} (bound : BoundS g m scope s) (h : brokenS s tr f = true) :
    ViolationS g m scope tr f := ⟨s, bound, brokenS_sound h⟩

end F0.V11
