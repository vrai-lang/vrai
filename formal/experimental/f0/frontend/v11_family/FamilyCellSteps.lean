import FamilyBranches

/-!
# Checking cutoff cases in groups

An undecided guard or invariant can ask for one cell. Check all values of
that cell and keep the others symbolic. A successful leaf proves the full
step obligation for every assignment that satisfies the declared invariants.
-/

namespace F0.V11.Family.Cells
open Sym

def checkNext (p : Program) (c : Cube) (s : Sv) : Sx Bool :=
  match (sinterp p.prog c budget).rn [s] (.call p.next [.var 0]) with
  | .need w => .need w
  | .done xs false =>
    if p.deadlock && xs.isEmpty then .ok false
    else checkAll (fun t => holdsAll p.prog c t p.invariants) xs
  | .done _ true => .ok false

theorem checkNext_ok {limit : Limits} {size : Nat} {p : Program} {c s ρ} (sat : c.Sat ρ) (h : checkNext p c s = .ok true)
    (pre : nice p.prog p.invariants (s.inst ρ) = true) :
    stepsWell p (nice p.prog p.invariants) limit size (s.inst ρ) = true := by
  have run : AgreesRun ρ (p.transition (s.inst ρ))
      ((sinterp p.prog c budget).rn [s] (.call p.next [.var 0])) :=
    (mirror (p := p.prog) sat budget).rn [s] (.call p.next [.var 0])
  unfold checkNext at h
  split at h <;> try cases h
  rename_i xs hr
  rw [hr] at run
  split at h <;> try cases h
  rename_i live
  have post := checkAll_ok (f := fun t => nice p.prog p.invariants (Sv.inst ρ t))
    (fun _ _ => holdsAll_ok sat) h
  unfold stepsWell movesWell
  rw [show p.transition (s.inst ρ) = .done (insts ρ xs) false from run]
  simp [insts_map, List.all_map, Function.comp_def, post, live, pre]

/-- The precondition is a hypothesis. If the entire run already checks,
there is no need to split input cells just to re-establish that hypothesis. -/
def leaf (p : Program) (c : Cube) (s : Sv) : Sx Bool :=
  match checkNext p c s with
  | .ok true => .ok true
  | next => (holdsAll p.prog c s p.invariants).bind fun b =>
    if b then next else .ok true

theorem leaf_ok {limit : Limits} {size : Nat} {p : Program} {c s ρ} (sat : c.Sat ρ) (h : leaf p c s = .ok true)
    (pre : nice p.prog p.invariants (s.inst ρ) = true) :
    stepsWell p (nice p.prog p.invariants) limit size (s.inst ρ) = true := by
  refine checkNext_ok sat ?_ pre
  unfold leaf at h
  split at h
  · assumption
  · cases e : holdsAll p.prog c s p.invariants with
    | ok b =>
      rw [e, (holdsAll_ok sat e).symm.trans pre] at h
      exact h
    | fault | need => rw [e] at h; cases h

inductive Mode where
  | joint
  | independent
  deriving Lean.ToExpr

def attempt (mode : Mode) (p : Program) (c : Cube) (s : Sv) : Sx Bool :=
  let test := match mode with
    | .joint => leaf p c s
    | .independent => separate p c s
  match test with
  | .need w => .need (refineRequest c w)
  | x => x

theorem attempt_ok {limit : Limits} {size : Nat} {mode p c s ρ} (sat : c.Sat ρ) (h : attempt mode p c s = .ok true)
    (pre : nice p.prog p.invariants (s.inst ρ) = true) :
    stepsWell p (nice p.prog p.invariants) limit size (s.inst ρ) = true := by
  cases mode <;> simp only [attempt] at h <;> split at h <;> try cases h
  · exact leaf_ok sat h pre
  · exact separate_ok sat h pre

def check (mode : Mode) (p : Program) (s : Sv) : Nat → Cube → Bool
  | 0, _ => false
  | n + 1, c => match attempt mode p c s with
    | .ok b => b
    | .need (.split i) => match c.casesOf i with
      | some ds => ds.all fun d => check mode p s n d.2
      | none => false
    | _ => false

theorem check_ok {limit : Limits} {size : Nat} {mode} {p : Program} {s : Sv} {ρ} (pre : nice p.prog p.invariants (s.inst ρ) = true) :
    ∀ {n c}, Cube.Sat c ρ → check mode p s n c = true →
      stepsWell p (nice p.prog p.invariants) limit size (s.inst ρ) = true
  | 0, _, _, h => by cases h
  | n + 1, c, sat, h => by
    rw [check] at h
    split at h
    · rename_i b e
      exact attempt_ok sat (h ▸ e) pre
    · split at h
      · rename_i ds e
        obtain ⟨d, m⟩ := casesOf_has sat e
        exact check_ok pre (casesOf_sat sat e m) (List.all_eq_true.mp h _ m)
      · cases h
    · cases h

/-- Checking separate subtrees still requires the exact split requested
by the evaluator and all the cases it produced. -/
theorem split_of {mode p s n c i ds}
    (e : attempt mode p c s = .need (.split i)) (cases : c.casesOf i = some ds)
    (all : (ds.all fun d => check mode p s n d.2) = true) :
    check mode p s (n + 1) c = true := by
  rw [check, e]
  simp only [cases]
  exact all

theorem cons_of {α : Type} {f : α → Bool} {w ws} (a : f w = true) (b : ws.all f = true) :
    (w :: ws).all f = true := by
  simp only [List.all_cons, a, b, Bool.and_self]

def state (k : Nat) (S : Sh) : Sv := (layout k S).make 0

def verify (p : Program) (s : Sv) (n : Nat) (c : Cube) : Bool :=
  check .independent p s n c || check .joint p s n c

theorem verify_of {mode p s n c} (h : check mode p s n c = true) : verify p s n c = true := by
  cases mode <;> simp [verify, h]

def sizeTest (P : Nat → Program) (S : Sh) (k : Nat) : Bool :=
  let l := layout (k + 1) S
  verify (P (k + 1)) (state (k + 1) S) (l.doms.length + 1) ⟨l.doms, []⟩

def grouped (P : Nat → Program) (S : Sh) (b : Nat) : Bool :=
  (List.range b).all (sizeTest P S)

theorem sufficient {P : Nat → Program} {S : Sh} {invs : List Nat} {init b extra : Nat} {limit : Limits}
    (inv : ∀ N, (P N).invariants = invs)
    (room : slots S = some extra)
    (starts : ((List.range b).all fun k => startsWell (P (k + 1)) (retain P S invs .invariants (k + 1)) init) = true)
    (small : grouped P S (b + extra) = true) :
    Sufficient P S (retain P S invs .invariants) false limit init b := by
  refine ⟨fun h => (saved room h).1, starts, ?_⟩
  intro m localFilter N v pos one fits good js valid size
  obtain ⟨ids, len, lt, see⟩ := (saved room fits).2
  have le : (js ++ ids).length ≤ b + extra := by rw [List.length_append]; omega
  obtain ⟨is, W, sub, k, hk, eq⟩ :=
    keep_few pos (fun i h => (List.mem_append.mp h).elim (valid i) (lt i)) le (by omega)
  obtain ⟨u, mem, rel⟩ := see is W fun i h => sub i (List.mem_append_right _ h)
  have pre := (localFilter N v).1 good is W u rel
  refine ⟨is, W, fun i h => sub i (List.mem_append_left _ h), u, rel, 0, Nat.zero_le _, ?_⟩
  rw [eq] at mem pre ⊢
  obtain ⟨ρ, sat, eq⟩ := assignment (covers_layout _ _ _ mem)
  unfold grouped at small
  have ok := List.all_eq_true.mp small k (List.mem_range.mpr hk)
  unfold retain at pre ⊢
  rw [← eq, ← inv (k + 1)] at pre ⊢
  rcases Bool.or_eq_true_iff.mp ok with h | h
  · exact check_ok pre sat h
  · exact check_ok pre sat h

end F0.V11.Family.Cells
