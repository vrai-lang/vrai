import V11Branch
import BranchInduct
import SymEdge

/-! Check a region in which progress is possible forever. The source atom
or its complement supplies the region. No search for a cycle is needed. -/
namespace F0.V11.BranchRegion
open Sym BranchInduct

def choose (test : Sv → Sx Bool) : List Sv → Sx Bool
  | [] => .ok false
  | s :: ss => (test s).bind fun b => if b then .ok true else choose test ss

theorem choose_sound {test} : ∀ {ss}, choose test ss = .ok true →
    ∃ s ∈ ss, test s = .ok true
  | [], h => by cases h
  | s :: ss, h => by
    unfold choose Sx.bind at h
    split at h <;> try contradiction
    rename_i b eq
    cases b
    · obtain ⟨t, m, yes⟩ := choose_sound h
      exact ⟨_, List.mem_cons_of_mem s m, yes⟩
    · exact ⟨s, List.mem_cons_self, eq⟩

def another (c : Cube) (s : Sv) (test : Sv → Sx Bool) (w : Sv) : Sx Bool :=
  (c.same sameDepth s w).bind fun same => if same then .ok false else test w

theorem another_sound {c ρ s w test} (sat : Cube.Sat c ρ)
    (h : another c s test w = .ok true) : w.inst ρ ≠ s.inst ρ ∧ test w = .ok true := by
  unfold another Sx.bind at h
  split at h <;> try contradiction
  rename_i b eq
  cases b
  · have t := same_tells (a := s) (b := w) (n := sameDepth) sat
    rw [eq] at t
    exact ⟨fun e => Bool.false_ne_true (t.mpr e.symm), h⟩
  · cases h

theorem edges {p : Program} {s : Sv} {c ρ ws} (sat : Cube.Sat c ρ)
    (ok : p.diagnostic (s.inst ρ) = .ok none)
    (act : action p.prog p.next c s = .ok ws) (v : V) :
    v ∈ p.edges (s.inst ρ) ↔ ∃ t ∈ ws, t.inst ρ = v := by
  unfold Program.diagnostic at ok
  unfold Program.edges
  split at ok <;> try contradiction
  rename_i vs failure look
  obtain ⟨b, ran⟩ := look_ran look
  have step : p.transition (s.inst ρ) = .done (insts ρ ws) false := action_sound sat act
  cases ran.symm.trans step
  rw [look]
  simp only [mem_dedup, insts_map, List.mem_map]

def isValue (j : JudgedW) (i : Nat) (want : Bool) (c : Cube) (s : Sv) : Sx Bool :=
  (predicate j.table i c s).bind fun b => .ok (b == want)

theorem isValue_sound {j i want c s ρ b} (sat : Cube.Sat c ρ)
    (ok : isValue j i want c s = .ok b) :
    ∃ actual, j.truth i (s.inst ρ) = .ok actual ∧ (b = true ↔ actual = want) := by
  unfold isValue Sx.bind at ok
  split at ok <;> cases ok
  rename_i a eq
  exact ⟨a, by simp only [JudgedW.truth, JudgedT.truth, predicate_sound sat eq], beq_iff_eq⟩

def stays (p : Program) (j : JudgedW) (i : Nat) (want : Bool) (s : Sv) (c : Cube) : Sx Bool :=
  let test := isValue j i want c
  (test s).bind fun inside =>
    if inside then
      (action p.prog p.next c s).bind fun ws =>
        if ws.all (c.equal s) then .ok true else choose (another c s test) ws
    else .ok true

def Remains (p : Program) (P : V → Prop) (v : V) : Prop :=
  (∀ w ∈ p.edges v, w = v) ∨ ∃ w ∈ p.edges v, w ≠ v ∧ P w

theorem stays_sound {p : Program} {s : Sv} {j i want c ρ} (sat : Cube.Sat c ρ)
    (good : p.diagnostic (s.inst ρ) = .ok none) (ok : stays p j i want s c = .ok true) :
    (∃ b, j.truth i (s.inst ρ) = .ok b) ∧
    (j.truth i (s.inst ρ) = .ok want → Remains p (fun v => j.truth i v = .ok want) (s.inst ρ)) := by
  simp only [stays, Sx.bind] at ok
  split at ok <;> try contradiction
  rename_i b eq
  obtain ⟨a, truth, iff⟩ := isValue_sound sat eq
  refine ⟨⟨a, truth⟩, fun inside => ?_⟩
  have haveValue : a = want := by simpa using truth.symm.trans inside
  subst a
  rw [ite_eq_left (iff.mpr rfl)] at ok
  split at ok <;> try contradiction
  rename_i ws act
  have moves := edges sat good act
  split at ok
  · rename_i all
    left
    intro w m
    obtain ⟨t, mt, rfl⟩ := (moves _).mp m
    exact (equal_sound sat (List.all_eq_true.mp all t mt)).symm
  · obtain ⟨t, mt, chosen⟩ := choose_sound ok
    obtain ⟨ne, yes⟩ := another_sound sat chosen
    obtain ⟨a, hit, eq⟩ := isValue_sound sat yes
    exact .inr ⟨_, (moves _).mpr ⟨t, mt, rfl⟩, ne, (eq.mp rfl) ▸ hit⟩

/-- The only instantiation of the progress principle is the source predicate
intersected with reachability. In particular, dead ends have a continuation
but a self-loop beside a changing move cannot witness progress. -/
def Region (p : Program) (j : JudgedW) (i : Nat) (want : Bool) : Prop :=
  (∀ v, Reached p v → ∃ b, j.truth i v = .ok b) ∧
  ∀ v, Reached p v → j.truth i v = .ok want →
    ∃ σ, p.Onward v σ ∧ ∀ n, j.truth i (σ n) = .ok want

theorem region_sound {p j i want f}
    (cover : BranchInduct.covers p f = true)
    (keep : BranchInduct.check p.prog (stays p j i want f.term) deep ⟨f.cube, []⟩ = true) :
    Region p j i want := by
  obtain ⟨safe, shape⟩ := BranchInduct.covers_sound cover
  have atState (v) (r : Reached p v) : (∃ b, j.truth i v = .ok b) ∧
      (j.truth i v = .ok want → Remains p (fun w => j.truth i w = .ok want) v) := by
    obtain ⟨ρ, c, rfl, sat, ok⟩ := on_shape keep (shape v r)
    exact stays_sound sat (safe _ r) ok
  refine ⟨fun v r => (atState v r).1, fun v r start => ?_⟩
  let I := fun w => Reached p w ∧ j.truth i w = .ok want
  have closed : ∀ w, I w → Remains p I w := by
    rintro w ⟨rw, good⟩
    rcases (atState w rw).2 good with dead | ⟨t, m, ne, inside⟩
    · exact .inl dead
    · exact .inr ⟨t, m, ne, .step rw m, inside⟩
  obtain ⟨σ, go, all⟩ := Program.stays (p := p) I closed (v := v) ⟨r, start⟩
  exact ⟨σ, go, fun n => (all n).2⟩

theorem persists {c : BranchContext} {j : JudgedW} {i}
    (form : j.form = .potentiallyAlways (.atom i))
    (region : Region c.base j i true)
    (starts : ∀ v ∈ c.base.starts, j.truth i v = .ok true) : c.Holds j := by
  constructor
  · intro v r k m
    simp only [form, Branch.atoms, List.mem_singleton] at m
    subst k
    exact region.1 v r
  · intro v m
    unfold JudgedW.At
    rw [form]
    simp only [Branch.At, JudgedW.Says]
    exact region.2 v (.start m) (starts v m)

theorem avoids {c : BranchContext} {j : JudgedW} {i v}
    (form : j.form = .inevitably (.atom i) ∨ ∃ k, j.form = .inevitablyWithin k (.atom i))
    (region : Region c.base j i false)
    (start : v ∈ c.base.starts) (no : j.truth i v = .ok false) : c.Fails j (.start v) := by
  obtain ⟨σ, go, all⟩ := region.2 v (.start start) no
  have never (n) (yes : j.Says i (σ n)) : False := by
    unfold JudgedW.Says at yes
    rw [all n] at yes
    cases yes
  constructor
  · intro w r k m
    rcases form with f | ⟨_, f⟩ <;>
      simp only [f, Branch.atoms, List.mem_singleton] at m <;>
      subst k <;> exact region.1 w r
  · refine ⟨start, fun hit => ?_⟩
    rcases form with f | ⟨_, f⟩
    · rw [f] at hit
      obtain ⟨n, yes⟩ := hit σ go
      exact never n yes
    · rw [f] at hit
      obtain ⟨n, _, yes⟩ := hit σ go
      exact never n yes

end F0.V11.BranchRegion
