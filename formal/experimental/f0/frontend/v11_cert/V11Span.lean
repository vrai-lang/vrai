import V11Constrain
import V11Replay

/-!
# Checking a trace in spans

A trace comes from the Rust engine by way of `V11Hint`, which writes it as a certificate and
notes where each step goes. This module has only the check. A trace becomes a violation when the
kernel has recomputed every step, every earlier check and the failure at the end.
-/

namespace F0.V11
open SourceSem (Failure)

/-! ## The check

A trace is listed last state first, as in `V11Replay`. Each step comes with a place: the
position of the next state among the successors. It is a hint, and it lets the kernel leave the
other successors unevaluated. A long trace is checked in spans of consecutive steps. Spans
join only end to end, so a gap leaves the whole trace without a proof. -/

/-- `v` has no failure and `w` is its successor number `n`. -/
def advances (p : Program) (v w : V) (n : Nat) : Bool :=
  match p.look v with
  | .ok (ws, none) => match nth ws n with | some u => w.same u | none => false
  | _ => false

/-- The first steps of a list of states, one for each place. -/
def follows (p : Program) : List V → List Nat → Bool
  | _, [] => true
  | w :: v :: vs, n :: ns => advances p v w n && follows p (v :: vs) ns
  | _, _ => false

/-- State `k` of the trace is a successor of state `k + 1`, which has no failure. -/
def StepAt (p : Program) (tr : List V) (k : Nat) : Prop :=
  ∃ w v, tr[k]? = some w ∧ tr[k + 1]? = some v ∧ p.diagnostic v = .ok none ∧ w ∈ p.edges v

/-- The `n` steps from position `i` hold. -/
def Span (p : Program) (tr : List V) (i n : Nat) : Prop := ∀ k, k < n → StepAt p tr (i + k)

/-- A trace of one state has no steps. -/
theorem Span.none {p tr i} : Span p tr i 0 := fun _ h => absurd h (Nat.not_lt_zero _)

theorem Span.join {p tr i n k} (a : Span p tr i n) (b : Span p tr (i + n) k) :
    Span p tr i (n + k) := by
  intro j hj
  by_cases h : j < n
  · exact a j h
  · have := b (j - n) (by omega)
    rwa [show i + n + (j - n) = i + j by omega] at this

theorem mem_nth {α} {x : α} : ∀ {xs : List α} {n}, nth xs n = some x → x ∈ xs
  | [], _, h => by cases h
  | _ :: _, 0, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, h => List.mem_cons_of_mem _ (mem_nth h)

theorem advances_sound {p : Program} {v w n} (h : advances p v w n = true) :
    p.diagnostic v = .ok none ∧ w ∈ p.edges v := by
  unfold advances at h
  split at h
  · rename_i ws e
    split at h
    · rename_i u hu
      cases same_iff.mp h
      simp only [Program.diagnostic, Program.edges, e, mem_dedup, true_and]
      exact mem_nth hu
    · cases h
  · cases h

theorem follows_at {p : Program} : ∀ {tr ns}, follows p tr ns = true →
    ∀ k, k < ns.length → StepAt p tr k
  | _, [], _, k, hk => by cases hk
  | [], _ :: _, h, _, _ => by cases h
  | [_], _ :: _, h, _, _ => by cases h
  | w :: v :: vs, n :: ns, h, k, hk => by
    simp only [follows, Bool.and_eq_true] at h
    cases k with
    | zero => exact ⟨w, v, rfl, rfl, advances_sound h.1⟩
    | succ k => exact follows_at (tr := v :: vs) h.2 k (by simpa using hk)

theorem span {p : Program} {tr i ns} (h : follows p (tr.drop i) ns = true) :
    Span p tr i ns.length := by
  intro k hk
  obtain ⟨w, v, a, b, c⟩ := follows_at h k hk
  rw [List.getElem?_drop] at a b
  exact ⟨w, v, a, b, c⟩

theorem spans_path {p : Program} : ∀ {tr : List V}, (∀ k, k + 1 < tr.length → StepAt p tr k) →
    (∃ s, tr.getLast? = some s ∧ s ∈ p.starts) →
    p.path tr ∧ ∀ x ∈ tr.tail, p.diagnostic x = .ok none
  | [], _, ⟨_, e, _⟩ => by cases e
  | [v], _, ⟨s, e, m⟩ => by cases e; exact ⟨m, by simp⟩
  | w :: v :: vs, h, ⟨s, e, m⟩ => by
    have ih := spans_path (tr := v :: vs)
      (fun k hk => h (k + 1) (by simpa using hk)) ⟨s, by simpa using e, m⟩
    obtain ⟨_, _, a, b, c, d⟩ := h 0 (by simp)
    cases a; cases b
    refine ⟨⟨ih.1, d⟩, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact c
    · exact ih.2 x hx

/-- The trace begins at an initial state and its last state has this failure. -/
def ends (p : Program) (tr : List V) (f : Failure) : Bool :=
  (match tr.getLast? with | some s => mem s p.starts | none => false) &&
  match tr with
  | w :: _ => (match p.look w with | .ok (_, some g) => decide (g = f) | _ => false)
  | [] => false

/-- Every step of the trace, a start and a failure at its two ends: a violation of the raw model. -/
theorem spanned {p : Program} {f} {tr : List V} {n : Nat} (steps : Span p tr 0 n)
    (all : Nat.beq tr.length (n + 1) = true) (h : ends p tr f = true) : p.Violation tr f := by
  have len := Nat.eq_of_beq_eq_true all
  simp only [ends, Bool.and_eq_true] at h
  have path := spans_path (p := p) (tr := tr)
    (fun k hk => by simpa using steps k (by omega)) (by
      have k := h.1
      split at k
      · rename_i s e; exact ⟨s, e, mem_iff.mp k⟩
      · cases k)
  cases tr with
  | nil => cases len
  | cons w rest =>
    refine ⟨path.1, path.2, ?_⟩
    have k := h.2
    simp only at k
    unfold Program.diagnostic
    split at k
    · rename_i e; rw [e, of_decide_eq_true k]
    · cases k

theorem replayed {g m scope p f} {tr : List V} {n : Nat} (bound : Bound g m scope p)
    (steps : Span p tr 0 n) (all : Nat.beq tr.length (n + 1) = true) (h : ends p tr f = true) :
    Violation g m scope tr f := ⟨p, bound, spanned steps all h⟩

/-- The same under constraints. The spans are those of the raw model, and `passes` then judges every
state of the whole trace from the one before it. So a trace that a constraint stops, or on which one
faults, is no counterexample, and no span can leave a state out of that check. -/
theorem replayedC {g m scope c f} {tr : List V} {n : Nat} (bound : BoundC g m scope c)
    (steps : Span c.base tr 0 n) (all : Nat.beq tr.length (n + 1) = true)
    (h : ends c.base tr f = true) (kept : c.passes tr = true) : ViolationC g m scope tr f :=
  ⟨c, bound, spanned steps all h, kept⟩

end F0.V11
