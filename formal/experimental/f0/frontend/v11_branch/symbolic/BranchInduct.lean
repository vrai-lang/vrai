import SymInduct

/-! Check a local obligation over a whole symbolic record. Split only on questions the
symbolic evaluator asks. No graph, collection of visited states or fixed point. -/

namespace F0.V11.BranchInduct
open Sym

/-- The first start proposes a shape, the starts and every transition must fit it.
Integer cells are arbitrary integers, not the values observed on any path. -/
def pattern : V → Fam
  | .con t vs =>
    let ds := vs.map fun
      | .int _ => Dom.int
      | .bool _ => .fin [.bool false, .bool true]
      | _ => .any
    ⟨⟨ds, []⟩, .con t ((List.range vs.length).map .cell)⟩
  | v => ⟨⟨[], []⟩, .val v⟩

def fits (f : Fam) (c : Cube) (s : Sv) : Bool :=
  match s.fields c with
  | some (_, xs) => c.seats xs f.cube && c.fits xs f.term s
  | none => false

theorem fits_sound {f c s ρ} (sat : Cube.Sat c ρ) (h : fits f c s = true) : f.Has (s.inst ρ) := by
  unfold fits at h
  split at h
  · obtain ⟨seats, fit⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨_, seats_sound sat seats, Sym.fits_sound sat fit⟩
  · cases h

def partition : Want → Option Move
  | .split i => some (.split i)
  | .ask a => some (.ask a)
  | _ => none

def check (p : Prog) (test : Cube → Sx Bool) : Nat → Ctx → Bool
  | 0, _ => false
  | n + 1, x => match test x.cube with
    | .ok b => b
    | .need w => match (partition w).bind (fun m => m.open (fun _ => p) x) with
      | some ys => ys.all (check p test n)
      | none => false
    | .fault => false

theorem check_sound {p test ρ} : ∀ {n x}, check p test n x = true → x.Valid (fun _ => p) ρ →
    ∃ c : Cube, c.Sat ρ ∧ test c = .ok true
  | 0, _, h, _ => by cases h
  | n + 1, x, h, v => by
    unfold check at h
    split at h
    · rename_i b e
      exact ⟨_, v.sat, h ▸ e⟩
    · rename_i w _
      cases e : partition w with
      | none => simp [e] at h
      | some m =>
        simp only [e, Option.bind] at h
        split at h
        · rename_i ys es
          obtain ⟨y, mem, ok⟩ := open_sound es v
          exact check_sound (List.all_eq_true.mp h y mem) ok
        · cases h
    · cases h

theorem run_lit {p n i v} : run p (n + 2) [] (.call i [.lit v]) =
    run p (n + 2) [v] (.call i [.var 0]) := rfl

def action (p : Prog) (i : Nat) (c : Cube) (s : Sv) : Sx (List Sv) :=
  match (sinterp p c budget).rn [s] (.call i [.var 0]) with
  | .done ws false => .ok ws
  | .done _ true => .fault
  | .need w => .need w

theorem action_sound {p i c s ρ ws} (sat : Cube.Sat c ρ) (h : action p i c s = .ok ws) :
    run p budget [] (.call i [.lit (s.inst ρ)]) = .done (insts ρ ws) false := by
  have m := (mirror (p := p) sat budget).rn [s] (.call i [.var 0])
  unfold action at h
  split at h <;> cases h
  rename_i e
  rw [e] at m
  rw [show budget = budget - 2 + 2 from rfl, run_lit]
  exact m

def predicate (p : Prog) (i : Nat) (c : Cube) (s : Sv) : Sx Bool :=
  (sev p c budget [s] (.call i [.var 0])).bind (Sv.truth c)

theorem predicate_sound {p i c s ρ b} (sat : Cube.Sat c ρ) (h : predicate p i c s = .ok b) :
    eval p budget [] (.call i [.lit (s.inst ρ)]) = .ok (.bool b) := by
  unfold predicate Sx.bind at h
  split at h <;> try contradiction
  rename_i t e
  have m := sev_ok sat e
  rw [truth_sound sat h] at m
  rw [show budget = budget - 2 + 2 from rfl, call_lit]
  exact m

theorem allS_mem {α} {test : α → Sx Bool} : ∀ {xs}, allS test xs = .ok true → ∀ a ∈ xs, test a = .ok true
  | [], _, _, h => by cases h
  | x :: xs, h, a, m => by
    cases e : test x with
    | ok b =>
      cases b <;> simp [allS, e] at h
      rcases List.mem_cons.mp m with rfl | m
      · exact e
      · exact allS_mem h a m
    | _ => simp [allS, e] at h

/-- The transition runs without fault, the shape is preserved and no state fails.
A terminal declaration never cuts an edge. -/
def step (p : Program) (f : Fam) (c : Cube) : Sx Bool :=
  (action p.prog p.next c f.term).bind fun ws =>
    if !ws.all (fits f c) || p.bounded || !p.invariants.isEmpty then .ok false
    else if !p.deadlock || !ws.isEmpty then .ok true
    else match p.terminal with
      | none => .ok false
      | some i => predicate p.prog i c f.term

theorem step_sound {p f c ρ} (sat : Cube.Sat c ρ) (h : step p f c = .ok true) :
    p.diagnostic (f.term.inst ρ) = .ok none ∧ ∀ w ∈ p.edges (f.term.inst ρ), f.Has w := by
  unfold step Sx.bind at h
  split at h <;> try contradiction
  rename_i ws act
  split at h
  · cases h
  rename_i ok
  have good : (ws.all (fits f c) = true ∧ p.bounded = false) ∧ p.invariants = [] := by
    simpa [not_or] using ok
  have look : p.look (f.term.inst ρ) = .ok (insts ρ ws, none) := by
    apply look_ok (p := p) (v := f.term.inst ρ) (action_sound sat act)
    · simp [Program.slots, good.1.2, good.2]
    · split at h
      · rename_i live
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at live
        rcases live with off | ne
        · exact .inl off
        · exact .inr (.inl (by cases ws <;> simp [insts] at ne ⊢))
      · split at h
        · cases h
        rename_i i e
        exact .inr (.inr ⟨i, e, predicate_sound sat h⟩)
  simp only [Program.diagnostic, Program.edges, look, true_and, mem_dedup, insts_map]
  intro w m
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp m
  exact fits_sound sat (List.all_eq_true.mp good.1.1 s hs)

def covers (p : Program) (f : Fam) : Bool :=
  p.starts.all (fun v => fits f nothing.cube (.val v)) &&
    check p.prog (step p f) deep ⟨f.cube, []⟩

theorem on_shape {p f test} (h : check p test deep ⟨Fam.cube f, []⟩ = true) {v} (inside : f.Has v) :
    ∃ ρ, ∃ c : Cube, f.term.inst ρ = v ∧ c.Sat ρ ∧ test c = .ok true := by
  obtain ⟨ρ, sat, rfl⟩ := inside
  obtain ⟨c, sat, ok⟩ := check_sound (ρ := ρ) h ⟨sat, by simp [HypsHold]⟩
  exact ⟨ρ, c, rfl, sat, ok⟩

theorem covers_sound {p f} (h : covers p f = true) : p.Safe ∧ ∀ v, Reached p v → f.Has v := by
  obtain ⟨start, next⟩ := Bool.and_eq_true _ _ |>.mp h
  have each : ∀ v, f.Has v → p.diagnostic v = .ok none ∧ ∀ w ∈ p.edges v, f.Has w := by
    intro v inside
    obtain ⟨ρ, c, rfl, sat, ok⟩ := on_shape next inside
    exact step_sound sat ok
  have all : ∀ v, Reached p v → f.Has v := by
    intro v r
    induction r with
    | start mem =>
      rename_i v
      exact fits_sound (ρ := fun _ => default) (s := .val v) (nothing_valid (T := fun _ => p.prog)).sat
        (List.all_eq_true.mp start v mem)
    | step _ mem ih => exact (each _ ih).2 _ mem
  exact ⟨fun v r => (each v (all v r)).1, all⟩

end F0.V11.BranchInduct
