import V11RecurrenceCert
import V11ConfinedFast

/-! Check a constrained safety step and a further condition on its raw
successors from the same evaluation of Next. -/

namespace F0.V11.FairTable
open Fast (Slots)

structure Plan where
  subject : ConfinedContext
  extra : V → List V → Bool

def step (s : Plan) (all : Tree) (v : V) (ns : List Nat) : Bool :=
  admitted s.subject.context none v && match s.subject.base.look v with
    | .ok (ws, none) => FastC.lands s.subject.context all (some v) ws ns &&
        s.extra v ws
    | _ => false

def Stepped (s : Plan) (all : Tree) (v : V) : Prop :=
  FastC.Stepped s.subject.context all v ∧ s.extra v (legal.steps s.subject.base v) = true

def Covered (s : Plan) (all t : Tree) : Prop := ∀ v, t.Mem v → Stepped s all v

theorem step_sound {s all v ns} (h : step s all v ns = true) : Stepped s all v := by
  simp only [step, Bool.and_eq_true] at h
  have ok := h.2
  split at ok
  · rename_i ws raw
    simp only [Bool.and_eq_true] at ok
    refine ⟨⟨admitted_iff.mp h.1, ws, raw, FastC.lands_all ok.1⟩, ?_⟩
    simp only [legal.steps, raw]
    exact ok.2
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

/-! For direct response, a proposed hop must be a raw successor
and pass both filters. Recover the existing route check. -/

def follows (c : ConfinedContext) (ways : Map Way) (v : V) (ws : List V) : Way → Bool
  | .step n w => mem w ws && admitted c.context (some v) w &&
      match ways.find w with | some y => Nat.blt y.left n | none => false
  | x => leadsQ c ways v x

theorem follows_sound {c : ConfinedContext} {ways : Map Way} {v x}
    (h : follows c ways v (legal.steps c.base v) x = true) :
    leadsQ c ways v x = true := by
  cases x with
  | loop => exact h
  | step n w =>
    simp only [follows, Bool.and_eq_true] at h
    have mem' := mem_iff.mp h.1.1
    exact Bool.and_eq_true _ _ |>.mpr
      ⟨mem_iff.mpr (List.mem_filter.mpr ⟨mem', h.1.2⟩), h.2⟩

def routing (c : ConfinedContext) (ways : Map Way) (v : V) (ws : List V) : Bool :=
  (ways.find v).any (follows c ways v ws)

theorem route {c ways v}
    (h : routing c ways v (legal.steps c.base v) = true) : Recurrence.route c ways v = true := by
  unfold routing at h
  unfold Recurrence.route
  cases found : ways.find v with
  | none => simp [found] at h
  | some x =>
    simp only [found, Option.any_some] at h
    exact follows_sound h

end F0.V11.FairTable
