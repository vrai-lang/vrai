import V11HandleRead
import V11ConstrainCert

/-!
# Certificates for models with handlers

The kernel checks a set of states or a trace against the program of the normal form, by the rules of
`V11Replay` and `V11ConstrainCert`. The other rules here compare two models, or run one action by its name.

No statement depends on this file. `V11HandleRead` has what the results mean.
-/

namespace F0.V11.Handle
open Surface
open SourceSem (Failure)
open F0.Canonical (Coverage)

/-! ## The two verdicts -/

/-- A closed set of states, for a model without constraints. -/
theorem safeH {g m scope n p all} (bound : BoundH g m scope n ⟨p, []⟩) (starts : p.starts.all all.has = true)
    (body : Clean p all all) : SafeH g m scope := ⟨n, _, bound, closed_safe starts body⟩

/-- The same for a model with constraints. -/
theorem safeHC {g m scope n c all} (bound : BoundH g m scope n c) (first : startsC c all = true)
    (body : CleanC c all all) : SafeH g m scope := ⟨n, c, bound, closedC first body⟩

theorem violationH {g m scope n c tr f} (bound : BoundH g m scope n c) (h : brokenC c tr f = true) :
    ViolationH g m scope tr f := by
  simp only [brokenC, Bool.and_eq_true] at h
  exact ⟨n, c, bound, broken_sound h.2, h.1⟩

/-! ## Two models with the same steps -/

def sameAll : List V → List V → Bool
  | [], [] => true
  | v :: vs, w :: ws => v.same w && sameAll vs ws
  | _, _ => false

theorem sameAll_eq : ∀ {vs ws}, sameAll vs ws = true → vs = ws
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | v :: vs, w :: ws, h => by
    simp only [sameAll, Bool.and_eq_true] at h
    rw [same_iff.mp h.1, sameAll_eq h.2]

/-- `good` for the first program, and the second gives the same successors in the same order. -/
def twin (p q : Program) (all : Tree) (v : V) : Bool :=
  match p.look v, q.look v with
  | .ok (ws, none), .ok (us, none) => ws.all all.has && sameAll ws us
  | _, _ => false

theorem twin_good {p q : Program} {all v} (h : twin p q all v = true) :
    good p all v = true ∧ p.look v = q.look v := by
  unfold twin at h
  split at h
  · rename_i a b
    simp only [Bool.and_eq_true] at h
    exact ⟨by simp only [good, a, h.1], by rw [a, b, sameAll_eq h.2]⟩
  · cases h

/-- One subtree of states is a unit of work, as in `Clean`. -/
def Alike (p q : Program) (all t : Tree) : Prop := t.every (twin p q all) = true

theorem Alike.node {p q all l v r} (a : Alike p q all l) (b : twin p q all v = true) (c : Alike p q all r) :
    Alike p q all (.node l v r) := by
  simp only [Alike, Tree.every] at *
  simp only [a, b, c, Bool.and_self]

/-- What it is for two programs to be one model: the same starts, the same reached states, and from each of
them the same successors in the same order. -/
structure Twins (p q : Program) : Prop where
  starts : p.starts = q.starts
  reached : ∀ v, Reached p v ↔ Reached q v
  looks : ∀ v, Reached p v → p.look v = q.look v

/-- One pass over a state set proves both programs safe, and that they are one model. -/
theorem twins {p q : Program} {all : Tree} (starts : sameAll p.starts q.starts = true)
    (first : p.starts.all all.has = true) (body : Alike p q all all) :
    p.Safe ∧ q.Safe ∧ Twins p q := by
  have begins := sameAll_eq starts
  have at_ : ∀ {v}, all.Mem v → good p all v = true ∧ p.look v = q.look v := fun m =>
    twin_good (Tree.every_mem body m)
  have inside : ∀ v, Reached p v → all.Mem v := by
    intro v h
    induction h with
    | start h => exact Tree.mem_of_has (List.all_eq_true.mp first _ h)
    | step _ e ih =>
      have g := (at_ ih).1
      unfold good at g
      split at g
      · rename_i ws l
        simp only [Program.edges, l, mem_dedup] at e
        exact Tree.mem_of_has (List.all_eq_true.mp g _ e)
      · cases g
  have looks : ∀ v, Reached p v → p.look v = q.look v := fun v h => (at_ (inside v h)).2
  have reached : ∀ v, Reached p v ↔ Reached q v := by
    refine fun v => ⟨fun h => ?_, fun h => ?_⟩
    · induction h with
      | start h => exact .start (begins ▸ h)
      | step r e ih => exact .step ih (by simpa only [Program.edges, looks _ r] using e)
    · induction h with
      | start h => exact .start (begins ▸ h)
      | step _ e ih => exact .step ih (by simpa only [Program.edges, looks _ ih] using e)
  have clean : p.Safe := by
    intro v r
    have g := (at_ (inside v r)).1
    unfold good at g
    unfold Program.diagnostic
    split at g
    · rename_i l; rw [l]
    · cases g
  refine ⟨clean, fun v r => ?_, begins, reached, looks⟩
  have r := (reached v).mpr r
  rw [← clean v r]
  simp only [Program.diagnostic, looks v r]

/-! ## One action -/

/-- The place of an action in the table of a graph. -/
def place (g : Graph) (owner name : String) : Option Nat :=
  (callable (actionsOf g) owner name).map (·.1)

/-- Run one action of a program on given values: all that it may give, in order, if there is no fault. -/
def gives (p : Program) (action : Option Nat) (args : List V) : Option (List V) :=
  match action with
  | none => none
  | some i => match run p.prog budget [] (.call i (args.map .lit)) with
    | .done vs false => some vs
    | _ => none

end F0.V11.Handle
