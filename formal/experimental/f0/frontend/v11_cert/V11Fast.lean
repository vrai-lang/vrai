import V11Replay

/-!
# Closure by slot

`V11Replay` finds each successor by searching a tree of states. Here a hint names the place
where each successor sits, so the kernel fetches one state and compares it once. Slots are
untrusted: a wrong, missing or extra slot makes the check fail, and it can prove nothing.

A slot is a path from the root of the tree, written as a number. Slot 1 is the root. An even
slot is slot `n / 2` of the left subtree and an odd one is slot `n / 2` of the right subtree.
The tree need not be in order.
-/

namespace F0.V11.Fast
open SourceSem (Res Failure)

/-- The state at a slot. The kernel computes these `Nat` functions directly. -/
def fetch : Tree → Nat → Option V
  | .leaf, _ => none
  | .node l v r, n => match Nat.beq n 1, Nat.beq (Nat.mod n 2) 0 with
    | true, _ => some v
    | false, true => fetch l (Nat.div n 2)
    | false, false => fetch r (Nat.div n 2)

theorem mem_fetch {v : V} : ∀ {t : Tree} {n}, fetch t n = some v → t.Mem v
  | .leaf, _, h => by cases h
  | .node l w r, n, h => by
    unfold fetch at h
    split at h
    · exact .inr (.inl (Option.some.inj h).symm)
    · exact .inl (mem_fetch h)
    · exact .inr (.inr (mem_fetch h))

/-- One slot for each state, in order, and nothing left over on either side. -/
def hits (all : Tree) : List V → List Nat → Bool
  | [], [] => true
  | w :: ws, n :: ns => (match fetch all n with | some v => w.same v | none => false) && hits all ws ns
  | _, _ => false

/-- Reading checked slots recovers the entire successor list, including duplicates in order. -/
theorem fetch_hits {all : Tree} : ∀ {ws ns}, hits all ws ns = true → ns.filterMap (fetch all) = ws
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | w :: ws, n :: ns, h => by
    simp only [hits, Bool.and_eq_true] at h
    have k := h.1
    split at k
    · rename_i v found
      simp only [List.filterMap_cons, found, same_iff.mp k, fetch_hits h.2]
    · cases k

theorem mem_hits {all : Tree} {ws ns} (h : hits all ws ns = true) : ∀ w ∈ ws, all.Mem w := by
  rw [← fetch_hits h]
  intro w m
  obtain ⟨_, _, e⟩ := List.mem_filterMap.mp m
  exact mem_fetch e

/-- This state has no failure, and its successors are the states at these slots. -/
def step (p : Program) (all : Tree) (v : V) (ns : List Nat) : Bool :=
  match p.look v with
  | .ok (ws, none) => hits all ws ns
  | _ => false

/-- Slots for the successors of each state of a tree of the same shape. -/
inductive Slots where
  | leaf
  | node (l : Slots) (ns : List Nat) (r : Slots)
  deriving Inhabited

def cover (p : Program) (all : Tree) : Tree → Slots → Bool
  | .leaf, .leaf => true
  | .node l v r, .node a ns b => cover p all l a && (step p all v ns && cover p all r b)
  | _, _ => false

/-- This state is clean and steps into `all`. The slots that showed it are forgotten. -/
def Stepped (p : Program) (all : Tree) (v : V) : Prop :=
  ∃ ws, p.look v = .ok (ws, none) ∧ ∀ w ∈ ws, all.Mem w

/-- Every state of `t` is clean and steps into `all`. -/
def Covered (p : Program) (all t : Tree) : Prop := ∀ v, t.Mem v → Stepped p all v

theorem step_sound {p all v ns} (h : step p all v ns = true) : Stepped p all v := by
  unfold step at h
  split at h
  · rename_i ws e; exact ⟨ws, e, mem_hits h⟩
  · cases h

theorem covered {p all} : ∀ {t s}, cover p all t s = true → Covered p all t
  | .leaf, _, _, _, m => m.elim
  | .node _ _ _, .leaf, h, _, _ => by cases h
  | .node l w r, .node a ns b, h, v, m => by
    simp only [cover, Bool.and_eq_true] at h
    rcases m with m | rfl | m
    · exact covered h.1 v m
    · exact step_sound h.2.1
    · exact covered h.2.2 v m

/-- `all` holds the starts and is closed under clean steps, so no reachable state fails. -/
theorem safe {g m scope p all ns} (bound : Bound g m scope p)
    (starts : hits all p.starts ns = true) (body : Covered p all all) : Safe g m scope :=
  ⟨p, bound, inductionSafe (all.Mem ·) (mem_hits starts) body⟩

end F0.V11.Fast
