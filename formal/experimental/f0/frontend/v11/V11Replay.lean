import V11System

/-!
# Replay: finite certificates checked by the kernel

A certificate for `Safe` is a search tree of states. The check walks the tree, recomputes every
successor and predicate, and looks each successor up. Nothing about the tree is trusted: a
missing, altered or misplaced state makes some lookup fail. A subtree is the unit of work, so
one large state set can be proved in separate files and joined with `Clean.node`.

`Bound` is proved once per model by reduction. Everything after it runs on the program literal.
-/

namespace F0.V11
open SourceSem (Failure Res)

inductive Tree where
  | leaf
  | node (l : Tree) (v : V) (r : Tree)
  deriving Inhabited

def Tree.has (v : V) : Tree → Bool
  | .leaf => false
  | .node l w r => match V.cmp v w with | .lt => l.has v | .eq => true | .gt => r.has v

def Tree.Mem (v : V) : Tree → Prop
  | .leaf => False
  | .node l w r => l.Mem v ∨ v = w ∨ r.Mem v

def Tree.count : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.count + 1 + r.count

theorem Tree.mem_of_has {v : V} : ∀ {t : Tree}, t.has v = true → t.Mem v
  | .node l w r, h => by
    unfold Tree.has at h
    split at h
    · exact .inl (mem_of_has h)
    · rename_i e; exact .inr (.inl (cmp_eq.mp e))
    · exact .inr (.inr (mem_of_has h))

def Tree.every (f : V → Bool) : Tree → Bool
  | .leaf => true
  | .node l v r => l.every f && (f v && r.every f)

theorem Tree.every_mem {f} {v : V} : ∀ {t : Tree}, t.every f = true → t.Mem v → f v = true
  | .node l w r, h, m => by
    simp only [Tree.every, Bool.and_eq_true] at h
    rcases m with m | rfl | m
    · exact every_mem h.1 m
    · exact h.2.1
    · exact every_mem h.2.2 m

/-- This state has no failure, and the whole set holds its successors. -/
def good (p : Program) (all : Tree) (v : V) : Bool :=
  match p.look v with
  | .ok (ws, none) => ws.all all.has
  | _ => false

def clean (p : Program) (all : Tree) (t : Tree) : Bool := t.every (good p all)

def Clean (p : Program) (all : Tree) (t : Tree) : Prop := clean p all t = true

/-- Two proved subtrees and the state between them are a proved tree. -/
theorem Clean.node {p all l v r} (a : Clean p all l) (b : good p all v = true)
    (c : Clean p all r) : Clean p all (.node l v r) := by
  simp only [Clean, clean, Tree.every] at *
  simp only [a, b, c, Bool.and_self]

theorem Clean.at {p all t} {v : V} (h : Clean p all t) (m : t.Mem v) : good p all v = true :=
  Tree.every_mem h m

theorem closed_safe {p : Program} {all : Tree} (starts : p.starts.all all.has = true)
    (body : Clean p all all) : p.Safe := by
  refine inductionSafe (all.Mem ·) (fun v h => ?_) (fun v h => ?_)
  · exact Tree.mem_of_has (List.all_eq_true.mp starts v h)
  · have g := body.at h
    unfold good at g
    split at g
    · rename_i ws e
      exact ⟨ws, e, fun w hw => Tree.mem_of_has (List.all_eq_true.mp g w hw)⟩
    · cases g

theorem safe {g m scope p all} (bound : Bound g m scope p) (starts : p.starts.all all.has = true)
    (body : Clean p all all) : Safe g m scope := ⟨p, bound, closed_safe starts body⟩

/-! ## Traces -/

def legal (p : Program) : List V → Bool
  | [] => false
  | [v] => mem v p.starts && good' v
  | w :: v :: vs => legal p (v :: vs) && good' w && mem w (steps v)
where
  good' (v : V) : Bool := match p.look v with | .ok (_, none) => true | _ => false
  steps (v : V) : List V := match p.look v with | .ok (ws, _) => ws | _ => []

def broken (p : Program) (tr : List V) (f : Failure) : Bool :=
  match tr with
  | [] => false
  | w :: rest =>
    (match p.look w with | .ok (_, some g) => decide (g = f) | _ => false) &&
    match rest with
    | [] => mem w p.starts
    | v :: _ => legal p rest && mem w (legal.steps p v)

theorem mem_steps {p : Program} {v w : V} (h : mem w (legal.steps p v) = true) : w ∈ p.edges v := by
  unfold legal.steps at h
  unfold Program.edges
  split at h
  · rename_i ws f e
    simp only [e, mem_dedup]
    exact mem_iff.mp h
  · cases h

theorem good_diagnostic {p : Program} {v : V} (h : legal.good' p v = true) :
    p.diagnostic v = .ok none := by
  unfold legal.good' at h
  unfold Program.diagnostic
  split at h
  · rename_i e; rw [e]
  · cases h

theorem legal_sound {p : Program} : ∀ {tr}, legal p tr = true →
    p.path tr ∧ ∀ v ∈ tr, p.diagnostic v = .ok none
  | [], h => by cases h
  | [v], h => by
    simp only [legal, Bool.and_eq_true] at h
    exact ⟨mem_iff.mp h.1, by simpa using good_diagnostic h.2⟩
  | w :: v :: vs, h => by
    simp only [legal, Bool.and_eq_true] at h
    have ih := legal_sound h.1.1
    refine ⟨⟨ih.1, mem_steps h.2⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact good_diagnostic h.1.2
    · exact ih.2 x hx

theorem broken_sound {p : Program} {tr f} (h : broken p tr f = true) : p.Violation tr f := by
  cases tr with
  | nil => cases h
  | cons w rest =>
    simp only [broken, Bool.and_eq_true] at h
    have last : p.diagnostic w = .ok (some f) := by
      have k := h.1
      unfold Program.diagnostic
      split at k
      · rename_i e; rw [e, of_decide_eq_true k]
      · cases k
    cases rest with
    | nil => exact ⟨mem_iff.mp h.2, by simp, last⟩
    | cons v vs =>
      simp only [Bool.and_eq_true] at h
      have l := legal_sound h.2.1
      exact ⟨⟨l.1, mem_steps h.2.2⟩, l.2, last⟩

theorem violation {g m scope p tr f} (bound : Bound g m scope p) (h : broken p tr f = true) :
    Violation g m scope tr f := ⟨p, bound, broken_sound h⟩

end F0.V11
