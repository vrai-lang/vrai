import FamilyCells

/-!
# Checking cutoff cases in groups

An undecided guard or invariant can ask for one cell. Check all values of
that cell and keep the others symbolic. A successful leaf proves the full
step obligation for every assignment that satisfies the declared invariants.
-/

namespace F0.V11.Family.Cells
open Sym

def checkAll {α : Type} (test : α → Sx Bool) : List α → Sx Bool
  | [] => .ok true
  | x :: xs => (test x).bind fun b => if b then checkAll test xs else .ok false

theorem checkAll_ok {α : Type} {test : α → Sx Bool} {f : α → Bool}
    (ok : ∀ x b, test x = .ok b → f x = b) :
    ∀ {xs b}, checkAll test xs = .ok b → xs.all f = b
  | [], _, h => by cases h; rfl
  | x :: xs, b, h => by
    rw [checkAll] at h
    cases e : test x with
    | ok a =>
      rw [e] at h
      rw [List.all_cons, ok x _ e]
      cases a with
      | false => cases h; rfl
      | true => exact checkAll_ok ok h
    | fault | need => rw [e] at h; cases h

def holdsAll (p : Prog) (c : Cube) (s : Sv) (is : List Nat) : Sx Bool :=
  checkAll (fun i => (sev p c budget [s] (.call i [.var 0])).bind (Sv.truth c)) is

theorem holdsAll_ok {p c s is ρ b} (sat : c.Sat ρ) (h : holdsAll p c s is = .ok b) :
    nice p is (s.inst ρ) = b := by
  unfold holdsAll at h
  unfold nice
  refine checkAll_ok ?_ h
  intro i a e
  cases r : sev p c budget [s] (.call i [.var 0]) with
  | ok t =>
    rw [r] at e
    have v : eval p budget [] (.call i [.lit (s.inst ρ)]) = .ok (V.bool a) :=
      (sev_ok sat r).trans (congrArg _ (truth_sound sat (s := t) e))
    rw [v]
    cases a <;> rfl
  | fault | need => rw [r] at e; cases e

def checkNext (p : Program) (c : Cube) (s : Sv) : Sx Bool :=
  match (sinterp p.prog c budget).rn [s] (.call p.next [.var 0]) with
  | .need w => .need w
  | .done xs false =>
    if p.deadlock && xs.isEmpty then .ok false
    else checkAll (fun t => holdsAll p.prog c t p.invariants) xs
  | .done _ true => .ok false

theorem checkNext_ok {p : Program} {c s ρ} (sat : c.Sat ρ) (h : checkNext p c s = .ok true)
    (pre : nice p.prog p.invariants (s.inst ρ) = true) :
    stepsWell p (nice p.prog p.invariants) (s.inst ρ) = true := by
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
  unfold stepsWell
  rw [show p.transition (s.inst ρ) = .done (insts ρ xs) false from run]
  simp [insts_map, List.all_map, Function.comp_def, post, live, pre]

/-- The precondition is a hypothesis. If the entire run already checks,
there is no need to split input cells just to re-establish that hypothesis. -/
def leaf (p : Program) (c : Cube) (s : Sv) : Sx Bool :=
  match checkNext p c s with
  | .ok true => .ok true
  | next => (holdsAll p.prog c s p.invariants).bind fun b =>
    if b then next else .ok true

theorem leaf_ok {p : Program} {c s ρ} (sat : c.Sat ρ) (h : leaf p c s = .ok true)
    (pre : nice p.prog p.invariants (s.inst ρ) = true) :
    stepsWell p (nice p.prog p.invariants) (s.inst ρ) = true := by
  refine checkNext_ok sat ?_ pre
  unfold leaf at h
  split at h
  · assumption
  · cases e : holdsAll p.prog c s p.invariants with
    | ok b =>
      rw [e, (holdsAll_ok sat e).symm.trans pre] at h
      exact h
    | fault | need => rw [e] at h; cases h

/-- A request about membership in a finite domain or a linear comparison
can be resolved by splitting one of its inputs. The evaluator still has
to decide the question on each branch. -/
def refineRequest (c : Cube) : Want → Want
  | .mark i _ => .split i
  | .ask a =>
    let i := a.ts.findSome? fun (_, i) => match nth c.doms i with
      | some (.fin (_ :: _ :: _)) => some i
      | _ => none
    (i.map Want.split).getD (.ask a)
  | w => w

def attempt (p : Program) (c : Cube) (s : Sv) : Sx Bool :=
  match leaf p c s with
  | .need w => .need (refineRequest c w)
  | x => x

theorem attempt_ok {p c s} (h : attempt p c s = .ok true) : leaf p c s = .ok true := by
  unfold attempt at h
  cases e : leaf p c s <;> rw [e] at h <;> first | exact h | cases h

def check (p : Program) (s : Sv) : Nat → Cube → Bool
  | 0, _ => false
  | n + 1, c => match attempt p c s with
    | .ok b => b
    | .need (.split i) => match c.casesOf i with
      | some ds => ds.all fun d => check p s n d.2
      | none => false
    | _ => false

theorem check_ok {p : Program} {s : Sv} {ρ} (pre : nice p.prog p.invariants (s.inst ρ) = true) :
    ∀ {n c}, Cube.Sat c ρ → check p s n c = true →
      stepsWell p (nice p.prog p.invariants) (s.inst ρ) = true
  | 0, _, _, h => by cases h
  | n + 1, c, sat, h => by
    rw [check] at h
    split at h
    · rename_i b e
      exact leaf_ok sat (attempt_ok (h ▸ e)) pre
    · split at h
      · rename_i ds e
        obtain ⟨d, m⟩ := casesOf_has sat e
        exact check_ok pre (casesOf_sat sat e m) (List.all_eq_true.mp h _ m)
      · cases h
    · cases h

/-- Checking separate subtrees still requires the exact split requested
by the evaluator and all the cases it produced. -/
theorem split_of {p s n c i ds}
    (e : attempt p c s = .need (.split i)) (cases : c.casesOf i = some ds)
    (all : (ds.all fun d => check p s n d.2) = true) :
    check p s (n + 1) c = true := by
  rw [check, e]
  simp only [cases]
  exact all

theorem cons_of {α : Type} {f : α → Bool} {w ws} (a : f w = true) (b : ws.all f = true) :
    (w :: ws).all f = true := by
  simp only [List.all_cons, a, b, Bool.and_self]

def state (k : Nat) (S : Sh) : Sv := (layout k S).make 0

def sizeTest (P : Nat → Program) (S : Sh) (k : Nat) : Bool :=
  let l := layout (k + 1) S
  check (P (k + 1)) (state (k + 1) S) (l.doms.length + 1) ⟨l.doms, []⟩

def grouped (P : Nat → Program) (S : Sh) (b : Nat) : Bool :=
  (List.range b).all (sizeTest P S)

theorem sufficient {P : Nat → Program} {S : Sh} {invs : List Nat} {init b : Nat}
    (inv : ∀ N, (P N).invariants = invs)
    (whole : S.whole = true)
    (starts : ((List.range b).all fun k => startsWell (P (k + 1)) (retain P S invs none (k + 1)) init) = true)
    (small : grouped P S b = true) :
    Sufficient P S (retain P S invs none) init b := by
  refine ⟨whole, starts, ?_⟩
  intro m localFilter k hk N v fits good is len W
  obtain ⟨u, mem, rel⟩ := view W whole fits
  have pre := (localFilter N v).1 good is W u rel
  rw [len] at mem pre
  refine ⟨u, rel, ?_⟩
  obtain ⟨ρ, sat, eq⟩ := assignment (covers_layout _ _ _ mem)
  unfold grouped at small
  have ok := List.all_eq_true.mp small k (List.mem_range.mpr hk)
  unfold retain at pre ⊢
  rw [← eq, ← inv (k + 1)] at pre ⊢
  exact check_ok pre sat ok

end F0.V11.Family.Cells
