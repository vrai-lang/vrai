import FamilyCells

/-!
# Undecided Boolean guards

If a conditional has the same result on both paths, its guard must
still return a Boolean. In particular, the operands of a comparison
must evaluate without a fault or a gap.
-/

namespace F0.V11.Family.Cells
open Sym

inductive Answer where
  | unknown
  | both
  | known (b : Bool)

def Answer.Holds (r : SourceSem.Res V) : Answer → Prop
  | .unknown => True
  | .both => ∃ b, r = .ok (.bool b)
  | .known b => r = .ok (.bool b)

def Answer.join : Answer → Answer → Answer
  | .unknown, _ | _, .unknown => .unknown
  | .known x, .known y => if x == y then .known x else .both
  | _, _ => .both

theorem join_ok {r x y} (h : Answer.Holds r x ∨ Answer.Holds r y) :
    Answer.Holds r (x.join y) := by
  cases x <;> cases y <;> simp only [Answer.join, Answer.Holds] at h ⊢ <;> try trivial
  · exact h.elim id id
  · rcases h with a | b
    · exact a
    · exact ⟨_, b⟩
  · rcases h with a | b
    · exact ⟨_, a⟩
    · exact b
  · rename_i x y
    by_cases eq : x = y
    · subst y
      simpa using h
    · simp only [beq_iff_eq, eq, ↓reduceIte]
      rcases h with a | b
      · exact ⟨_, a⟩
      · exact ⟨_, b⟩

def chooseAnswer (guard : Answer) (yes no : Unit → Answer) : Answer :=
  match guard with
  | .unknown => .unknown
  | .known true => yes ()
  | .known false => no ()
  | .both => (yes ()).join (no ())

theorem chooseAnswer_ok {r x y a b g} (guard : Answer.Holds r g)
    (yes : Answer.Holds x a) (no : Answer.Holds y b) :
    Answer.Holds (onBool r (fun _ => x) (fun _ => y) .fault .gap)
      (chooseAnswer g (fun _ => a) (fun _ => b)) := by
  cases g with
  | unknown => trivial
  | known v =>
    rw [show r = .ok (.bool v) from guard]
    cases v
    · exact no
    · exact yes
  | both =>
    obtain ⟨v, rfl⟩ := guard
    cases v
    · exact join_ok (.inr no)
    · exact join_ok (.inl yes)

/-- A known bit, or a bit whose value still depends on the assignment. -/
def asAnswer (c : Cube) : Sr → Answer
  | .ok s => match s.bit c with
    | some (.lit b) => .known b
    | some _ => .both
    | none => .unknown
  | _ => .unknown

theorem asAnswer_ok {p c n env e ρ} (sat : c.Sat ρ) :
    Answer.Holds (eval p n (insts ρ env) e) (asAnswer c (sev p c n env e)) := by
  cases h : sev p c n env e with
  | ok s =>
    rw [insts_map, sev_ok sat h]
    cases k : s.bit c with
    | none => simp only [asAnswer, k, Answer.Holds]
    | some b =>
      rw [bit_sound sat k]
      cases b <;> simp only [asAnswer, k, Answer.Holds, Bit.inst] <;> exact ⟨_, rfl⟩
  | fault | need => trivial

def comparison (p : Prog) (c : Cube) (n : Nat) (env : List Sv) (a b : Core) : Answer :=
  match sev p c n env a, sev p c n env b with
  | .ok _, .ok _ => .both
  | _, _ => .unknown

theorem comparison_ok {p c n env a b ρ} (sat : c.Sat ρ) {o : Op} (op : o = .eq ∨ o = .ne) :
    Answer.Holds (eval p (n+1) (insts ρ env) (.op o [a,b])) (comparison p c n env a b) := by
  unfold comparison
  split <;> try trivial
  rename_i x y ha hb
  change ∃ z, (evals (eval p n (insts ρ env)) [a,b]).bind (apply o) = .ok (.bool z)
  simp only [insts_map, evals, sev_ok sat ha, sev_ok sat hb]
  rcases op with rfl | rfl <;> exact ⟨_, rfl⟩

def Answer.negate : Answer → Answer
  | .unknown => .unknown
  | .both => .both
  | .known b => .known (!b)

theorem negate_ok {p n env a x}
    (h : Answer.Holds (eval p n env a) x) :
    Answer.Holds (eval p (n+1) env (.op .not [a])) x.negate := by
  change Answer.Holds ((evals (eval p n env) [a]).bind (apply .not)) _
  cases x with
  | unknown => trivial
  | known b =>
    rw [evals, show eval p n env a = .ok (.bool b) from h]
    rfl
  | both =>
    obtain ⟨b, hb⟩ := h
    rw [evals, hb]
    exact ⟨!b, rfl⟩

def answer (p : Prog) (c : Cube) (env : List Sv) : Nat → Core → Answer
  | 0, _ => .unknown
  | n+1, e => match asAnswer c (sev p c (n+1) env e) with
    | .unknown => match e with
      | .op .eq [a,b] | .op .ne [a,b] => comparison p c n env a b
      | .op .not [a] => (answer p c env n a).negate
      | .ite g a b => chooseAnswer (answer p c env n g)
        (fun _ => answer p c env n a) (fun _ => answer p c env n b)
      | _ => .unknown
    | result => result

theorem answer_ok {p c env ρ} (sat : c.Sat ρ) :
    ∀ n e, Answer.Holds (eval p n (insts ρ env) e) (answer p c env n e)
  | 0, _ => trivial
  | n+1, e => by
    unfold answer
    split
    · split
      · exact comparison_ok sat (.inl rfl)
      · exact comparison_ok sat (.inr rfl)
      · exact negate_ok (answer_ok sat n _)
      · exact chooseAnswer_ok (answer_ok sat n _) (answer_ok sat n _) (answer_ok sat n _)
      · trivial
    · exact asAnswer_ok sat

end F0.V11.Family.Cells
