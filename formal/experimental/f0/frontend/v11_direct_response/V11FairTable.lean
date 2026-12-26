import V11RecurrenceCert
import V11ConfinedFast

/-! Check the state's fair continuation and the constrained safety step
from one evaluation of Next. A proposed hop must be a raw successor and
pass both filters. The proof recovers the existing route check. -/

namespace F0.V11.FairTable
open Fast (Slots)

structure Plan where
  subject : ConfinedContext
  ways : Map Way

def follows (s : Plan) (v : V) (ws : List V) : Way → Bool
  | .step n w => mem w ws && admitted s.subject.context (some v) w &&
      match s.ways.find w with | some y => Nat.blt y.left n | none => false
  | x => leadsQ s.subject s.ways v x

theorem follows_sound {s : Plan} {v ws x}
    (raw : s.subject.base.look v = .ok (ws, none)) (h : follows s v ws x = true) :
    leadsQ s.subject s.ways v x = true := by
  cases x with
  | loop => exact h
  | step n w =>
    simp only [follows, Bool.and_eq_true] at h
    have mem' : w ∈ legal.steps s.subject.base v := by
      simp only [legal.steps, raw]
      exact mem_iff.mp h.1.1
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨mem_iff.mpr (List.mem_filter.mpr ⟨mem', h.1.2⟩), h.2⟩

def step (s : Plan) (all : Tree) (v : V) (ns : List Nat) : Bool :=
  admitted s.subject.context none v && match s.subject.base.look v with
    | .ok (ws, none) => FastC.lands s.subject.context all (some v) ws ns &&
        (s.ways.find v).any (follows s v ws)
    | _ => false

def Stepped (s : Plan) (all : Tree) (v : V) : Prop :=
  FastC.Stepped s.subject.context all v ∧ Recurrence.route s.subject s.ways v = true

def Covered (s : Plan) (all t : Tree) : Prop := ∀ v, t.Mem v → Stepped s all v

theorem step_sound {s all v ns} (h : step s all v ns = true) : Stepped s all v := by
  simp only [step, Bool.and_eq_true] at h
  have ok := h.2
  split at ok
  · rename_i ws raw
    simp only [Bool.and_eq_true] at ok
    refine ⟨⟨admitted_iff.mp h.1, ws, raw, FastC.lands_all ok.1⟩, ?_⟩
    unfold Recurrence.route
    cases found : s.ways.find v with
    | none => simp [found] at ok
    | some x =>
      simp only [found, Option.any_some] at ok
      exact follows_sound raw ok.2
  · cases ok

def cover (s : Plan) (all : Tree) : Tree → Slots → Bool
  | .leaf, .leaf => true
  | .node l v r, .node a ns b => cover s all l a && (step s all v ns && cover s all r b)
  | _, _ => false

theorem Covered.node {s all l v r} (a : Covered s all l) (b : Stepped s all v)
    (d : Covered s all r) : Covered s all (.node l v r) := by
  intro w m
  rcases m with m | rfl | m
  · exact a w m
  · exact b
  · exact d w m

theorem covered {s all} : ∀ {t slots}, cover s all t slots = true → Covered s all t
  | .leaf, _, _ => fun _ m => m.elim
  | .node _ _ _, .leaf, h => by cases h
  | .node l w r, .node a ns b, h => by
    simp only [cover, Bool.and_eq_true] at h
    exact Covered.node (covered h.1) (step_sound h.2.1) (covered h.2.2)

theorem Covered.safe {s all t} (h : Covered s all t) : FastC.Covered s.subject.context all t :=
  fun v mem => (h v mem).1

end F0.V11.FairTable
