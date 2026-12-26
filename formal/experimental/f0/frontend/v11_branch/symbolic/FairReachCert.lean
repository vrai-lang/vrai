import FairReach
import BranchInduct
import SymEdge
import V11TemporalCert

/-! Witnesses carry an index of a hit on a fair lasso from each start.
For a negative result we prove a sufficient obstruction for *all* possible hits:
no move changes the state but a raw fairness action can change it. -/

namespace F0.V11.FairReach
open Sym BranchInduct

def witness (q : Question) (v : V) (l : Loop V) (n : Nat) : Bool :=
  (l.run 0).same v && q.context.fairly l &&
    (q.bound.all fun k => decide (changed l.run 0 n ≤ k)) &&
    match q.test (l.run n) with
    | .ok true => true
    | _ => false

theorem witness_sound {q v l n} (ok : witness q v l n = true) : q.Hit v := by
  simp only [witness, Bool.and_eq_true, same_iff] at ok
  obtain ⟨⟨⟨start, fair⟩, bound⟩, hit⟩ := ok
  obtain ⟨runs, keeps⟩ := TemporalContext.fairly_sound fair
  refine ⟨_, start, runs, keeps, n, fun k e => ?_, ?_⟩
  · simpa [e] using bound
  · split at hit <;> first | assumption | contradiction

def changes (q : Question) (c : Cube) (s : Sv) (k : Clause) : Bool :=
  match action q.fair.table k.act c s with
  | .ok ws => ws.any fun w => match c.same sameDepth s w with
    | .ok false => true
    | _ => false
  | _ => false

theorem changes_sound {q c s k ρ} (sat : Cube.Sat c ρ) (ok : changes q c s k = true) :
    ¬ q.fair.Disabled k (s.inst ρ) := by
  unfold changes at ok
  split at ok <;> try contradiction
  rename_i ws act
  obtain ⟨w, m, diff⟩ := List.any_eq_true.mp ok
  split at diff <;> try contradiction
  rename_i ne
  have tells := same_tells (a := s) (b := w) (n := sameDepth) sat
  rw [ne] at tells
  have different : (s.inst ρ).same (w.inst ρ) ≠ true := fun e =>
    Bool.false_ne_true (tells.mpr (same_iff.mp e))
  have mem : w.inst ρ ∈ (insts ρ ws).filter (!(s.inst ρ).same ·) := by
    simp only [List.mem_filter, insts_map, Bool.not_eq_true']
    exact ⟨List.mem_map_of_mem m, by simpa using different⟩
  intro disabled
  simp only [Fairness.Disabled, Fairness.changes, action_sound sat act, Run.whole,
    SourceSem.Res.ok.injEq] at disabled
  rw [disabled] at mem
  cases mem

def stuck (q : Question) (c : Cube) (s : Sv) : Sx Bool :=
  (action q.program.prog q.program.next c s).bind fun ws =>
    .ok (ws.all (c.equal s) && q.fair.clauses.any (changes q c s))

def Trap (q : Question) (v : V) : Prop :=
  (∀ w ∈ q.program.edges v, w = v) ∧ ∃ k ∈ q.fair.clauses, ¬ q.fair.Disabled k v

theorem stuck_sound {q c s ρ} (sat : Cube.Sat c ρ) (h : stuck q c s = .ok true) :
    Trap q (s.inst ρ) := by
  unfold stuck Sx.bind at h
  split at h <;> try contradiction
  rename_i ws act
  obtain ⟨all, one⟩ := Bool.and_eq_true _ _ |>.mp (Sx.ok.inj h)
  obtain ⟨k, hk, yes⟩ := List.any_eq_true.mp one
  refine ⟨fun w m => ?_, k, hk, changes_sound sat yes⟩
  unfold Program.edges at m
  split at m
  · rename_i vs result look
    obtain ⟨b, ran⟩ := look_ran look
    have step : q.program.transition (s.inst ρ) = .done (insts ρ ws) false := action_sound sat act
    cases ran.symm.trans step
    rw [mem_dedup, insts_map] at m
    obtain ⟨t, mem, rfl⟩ := List.mem_map.mp m
    exact (equal_sound sat (List.all_eq_true.mp all t mem)).symm
  · cases m

/-- A stutter never discharges a fairness clause, weak or strong. -/
theorem trapped {q v σ} (trap : Trap q v) (runs : q.program.Runs σ) (fair : q.fair.Fair σ)
    (n : Nat) (hit : σ n = v) : False := by
  obtain ⟨closed, k, hk, enabled⟩ := trap
  have fixed : ∀ i, n ≤ i → σ i = v := by
    intro i le
    induction le with
    | refl => exact hit
    | step _ ih =>
      rename_i i _
      have move := runs i
      rw [ih] at move
      exact move.elim id (closed _)
  rcases fair k hk with idle | taken
  · split at idle
    · obtain ⟨m, le, h⟩ := idle n
      exact enabled (fixed m le ▸ h)
    · obtain ⟨j, h⟩ := idle
      exact enabled (fixed (n + j) (by omega) ▸ h (n + j) (by omega))
  · obtain ⟨m, le, ws, eq, mem⟩ := taken n
    rw [fixed m le] at eq
    rw [fixed (m + 1) (by omega)] at mem
    unfold Fairness.changes at eq
    split at eq <;> cases eq
    have diff := (List.mem_filter.mp mem).2
    simp [same_iff.mpr (rfl : v = v)] at diff

def localCheck (q : Question) (negative : Bool) (s : Sv) (c : Cube) : Sx Bool :=
  (allS (fun k : Clause => (action q.fair.table k.act c s).bind fun _ => .ok true)
    q.fair.clauses).bind fun valid =>
    if !valid then .ok false else
    (predicate q.table q.atom c s).bind fun hit =>
      if negative && hit then stuck q c s else .ok true

theorem local_sound {q negative s c ρ} (sat : Cube.Sat c ρ)
    (ok : localCheck q negative s c = .ok true) :
    q.Answers (s.inst ρ) ∧ (negative = true → q.test (s.inst ρ) = .ok true → Trap q (s.inst ρ)) := by
  unfold localCheck Sx.bind at ok
  split at ok <;> try contradiction
  rename_i valid all
  cases valid <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false] at ok
  · cases ok
  unfold Sx.bind at ok
  split at ok <;> try contradiction
  rename_i b e
  have truth : q.test (s.inst ρ) = .ok b := by
    simp only [Question.test, JudgedT.truth, predicate_sound sat e]
  refine ⟨⟨⟨_, truth⟩, fun k hk => ?_⟩, fun neg hit => ?_⟩
  · have ran := allS_mem all k hk
    unfold Sx.bind at ran
    split at ran <;> try contradiction
    rename_i ws act
    simp only [Fairness.changes, action_sound sat act, Run.whole]
    exact ⟨_, rfl⟩
  · cases truth.symm.trans hit
    subst negative
    exact stuck_sound sat ok

inductive Evidence where
  | paths (runs : List (Loop V × Nat))
  | traps

def Evidence.negative : Evidence → Bool
  | .paths _ => false
  | .traps => true

def accepts (q : Question) (e : Evidence) : Bool :=
  match q.program.starts with
  | [] => false
  | v :: _ =>
    let f := BranchInduct.pattern v
    BranchInduct.covers q.program f &&
      BranchInduct.check q.program.prog (localCheck q e.negative f.term) deep ⟨f.cube, []⟩ &&
      match e with
      | .paths ls => zipAll (fun s l => witness q s l.1 l.2) q.program.starts ls
      | .traps => true

theorem proved {g m q e} (source : readQuestion g m = some q) (ok : accepts q e = true) :
    Claim g m q.place (!e.negative) := by
  unfold accepts at ok
  split at ok <;> try contradiction
  rename_i v rest first
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨body, tests⟩, paths⟩ := ok
  obtain ⟨safe, inside⟩ := BranchInduct.covers_sound body
  have localOk (w) (r : Reached q.program w) :
      q.Answers w ∧ (e.negative = true → q.test w = .ok true → Trap q w) := by
    obtain ⟨ρ, c, rfl, sat, valid⟩ := on_shape tests (inside w r)
    exact local_sound sat valid
  refine ⟨q, source, rfl, by simp [first], safe, fun w r => (localOk w r).1, ?_⟩
  cases e with
  | paths ls =>
    refine ⟨fun _ w mem => ?_, fun _ => rfl⟩
    change zipAll (fun s (l : Loop V × Nat) => witness q s l.1 l.2) q.program.starts ls = true at paths
    obtain ⟨l, good⟩ := zipAll_mem paths w mem
    exact witness_sound good
  | traps =>
    refine ⟨fun h => (by cases h), fun all => ?_⟩
    have start : v ∈ q.program.starts := by simp [first]
    obtain ⟨σ, from_, runs, fair, n, _, hit⟩ := all v start
    have reached : ∀ i, Reached q.program (σ i) := by
      intro j
      induction j with
      | zero => exact .start (from_ ▸ start)
      | succ i ih =>
        rcases runs i with stay | move
        · exact stay ▸ ih
        · exact .step ih move
    exact (trapped ((localOk _ (reached n)).2 rfl hit) runs fair n rfl).elim

end F0.V11.FairReach
