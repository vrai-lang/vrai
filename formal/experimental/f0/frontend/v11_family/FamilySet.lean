import FamilySafe
import FamilyPath
import SymLinear

/-!
# Preservation of declared cardinality bounds

Keep the elements symbolic. For each arbitrary atom, branch on membership
and on whether the set has room. The kernel must identify the whole run,
including all guards and alternatives, before these cases can be used.
-/

namespace F0.V11.Family.Sets

def HoldsSet (N cap : Nat) (xs : List V) : Prop :=
  xs.length ≤ cap ∧ ∀ v ∈ xs, v ∈ atoms N

private theorem insert_length (v : V) : ∀ xs, (insert v xs).length ≤ xs.length + 1
  | [] => by simp [insert]
  | w :: ws => by
    have := insert_length v ws
    unfold insert
    split <;> simp <;> omega

private theorem normalize_length : ∀ xs, (toSet xs).length ≤ xs.length
  | [] => by simp [toSet]
  | v :: vs => by
    have := normalize_length vs
    exact Nat.le_trans (insert_length v _) (Nat.succ_le_succ this)

inductive Update where
  | keep | clear | add | remove

def Update.eval (xs : List V) (x : V) : Update → List V
  | .keep => xs
  | .clear => []
  | .add => toSet (xs ++ [x])
  | .remove => xs.filter fun y => !mem y [x]

def Update.allowed (room : Bool) : Update → Bool
  | .add => room
  | _ => true

def room (cap : Nat) (xs : List V) := ilt (.ofNat xs.length) (.ofNat cap)

theorem kept {N cap xs x} (h : HoldsSet N cap xs) (i : x ∈ atoms N) :
    ∀ u : Update, u.allowed (room cap xs) = true → HoldsSet N cap (u.eval xs x)
  | .keep, _ => h
  | .clear, _ => ⟨Nat.zero_le _, fun _ m => by cases m⟩
  | .add, ok => by
    have lt : xs.length < cap := Int.ofNat_lt.mp (Sym.ilt_iff.mp ok)
    refine ⟨Nat.le_trans (normalize_length _) (by simp; omega), ?_⟩
    intro v m
    rcases List.mem_append.mp (mem_toSet.mp m) with a | a
    · exact h.2 _ a
    · exact List.mem_singleton.mp a ▸ i
  | .remove, _ => ⟨Nat.le_trans (List.length_filter_le _ _) h.1,
      fun _ m => h.2 _ (List.mem_filter.mp m).1⟩

inductive Test where
  | member | space
  | neg (t : Test)

def Test.eval (inside space : Bool) : Test → Bool
  | .member => inside
  | .space => space
  | .neg t => !(t.eval inside space)

inductive Rule where
  | stop
  | ret (u : Update)
  | branch (t : Test) (yes no : Rule)
  | both (a b : Rule)

def Rule.updates (inside space : Bool) : Rule → List Update
  | .stop => []
  | .ret u => [u]
  | .branch t a b => if t.eval inside space then a.updates inside space else b.updates inside space
  | .both a b => a.updates inside space ++ b.updates inside space

abbrev Pack := List V → V

def Rule.play (pack : Pack) (cap : Nat) (xs : List V) (x : V) : Rule → Run
  | .stop => .done [] false
  | .ret u => .done [pack (u.eval xs x)] false
  | .branch t a b => onBool (.ok (.bool (t.eval (mem x xs) (room cap xs))))
      (fun _ => a.play pack cap xs x) (fun _ => b.play pack cap xs x) (.done [] true) .gap
  | .both a b => (a.play pack cap xs x).join (b.play pack cap xs x)

theorem play_eq (pack : Pack) (cap : Nat) (xs : List V) (x : V) : ∀ r : Rule,
    r.play pack cap xs x = .done ((r.updates (mem x xs) (room cap xs)).map fun u => pack (u.eval xs x)) false
  | .stop | .ret _ => rfl
  | .branch t a b => by
    simp only [Rule.play, Rule.updates, play_eq pack cap xs x a, play_eq pack cap xs x b]
    cases t.eval (mem x xs) (room cap xs) <;> rfl
  | .both a b => by
    simp only [Rule.play, Rule.updates, play_eq pack cap xs x a, play_eq pack cap xs x b, List.map_append]
    rfl

/-- Check every alternative. For deadlock, a member suffices when
the set is inhabited and any atom works in the empty set. -/
def Rule.valid (r : Rule) (deadlock : Bool) : Bool :=
  [false, true].all fun inside => [false, true].all fun space =>
    let us := r.updates inside space
    us.all (Update.allowed space) && (!(deadlock && (inside || space)) || !us.isEmpty)

def Covered (pack : Pack) (N cap : Nat) (v : V) := ∃ xs, v = pack xs ∧ HoldsSet N cap xs

theorem moves (pack : Pack) (N cap : Nat) (pos : 0 < N) (r : Rule) (dl : Bool)
    (live : dl = true → 0 < cap) (checked : r.valid dl = true) (xs : List V) (h : HoldsSet N cap xs) :
    ∃ ws, runs (fun x => r.play pack cap xs x) (atoms N) = .done ws false ∧
      (dl && ws.isEmpty) = false ∧ ∀ w ∈ ws, Covered pack N cap w := by
  have bit : ∀ b : Bool, b ∈ [false, true] := by intro b; cases b <;> simp
  have good (x : V) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (List.all_eq_true.mp checked _ (bit (mem x xs))) _ (bit (room cap xs)))
  have ok : Runs True (Covered pack N cap) (runs (fun x => r.play pack cap xs x) (atoms N)) :=
    runs_runs fun x i => by
      rw [play_eq]
      refine ⟨fun w m => ?_, by simp⟩
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp m
      exact ⟨_, rfl, kept h i u (List.all_eq_true.mp (good x).1 u hu)⟩
  cases e : runs (fun x => r.play pack cap xs x) (atoms N) with
  | gap => rw [e] at ok; exact (ok trivial).elim
  | done ws fault =>
    rw [e] at ok
    have no : fault = false := Bool.eq_false_iff.mpr fun t => ok.2 t trivial
    subst fault
    refine ⟨ws, rfl, ?_, ok.1⟩
    cases ws with
    | cons => simp
    | nil =>
      cases dl with
      | false => rfl
      | true =>
        obtain ⟨x, i, yes⟩ : ∃ x ∈ atoms N, (mem x xs || room cap xs) = true := by
          cases xs with
          | nil =>
            refine ⟨atomV 0, List.mem_map.mpr ⟨0, List.mem_range.mpr pos, rfl⟩, ?_⟩
            exact Sym.ilt_iff.mpr (Int.ofNat_lt.mpr (live rfl))
          | cons x xs =>
            have i : x ∈ x :: xs := List.mem_cons_self
            exact ⟨x, h.2 x i, by rw [mem_iff.mpr i]; rfl⟩
        have empty := runs_none e x i
        rw [play_eq] at empty
        have none := (Run.done.inj empty).1
        have active := (good x).2
        simp [yes, List.map_eq_nil_iff.mp none] at active

theorem safe (P : Nat → Program) (K : Nat → List Constraint) (init inv : Nat) (pack : Pack) (cap : Nat)
    (r : Rule) (N : Nat) (pos : 0 < N) (free : K N = []) (z : (P N).terminal = none)
    (unbounded : (P N).bounded = false)
    (first : run (P N).prog budget [] (.call init []) = .done [pack []] false)
    (only : (P N).invariants = [inv])
    (tested : ∀ xs, eval (P N).prog budget [] (.call inv [.lit (pack xs)]) =
      .ok (.bool (ile (.ofNat xs.length) (.ofNat cap))))
    (step : ∀ xs, (P N).transition (pack xs) =
      runs (fun x => r.play pack cap xs x) (atoms N))
    (live : ((P N).deadlock && (cap == 0)) = false)
    (checked : r.valid (P N).deadlock = true) : SafeAt P K init N := by
  refine ⟨[pack []], first, rfl, ?_⟩
  unfold Context.Safe
  simp only [free]
  refine inductionSafe (Covered pack N cap) ?_ ?_
  · intro v m
    rw [List.mem_singleton.mp (mem_compact.mp m)]
    exact ⟨[], rfl, Nat.zero_le _, fun _ i => by cases i⟩
  rintro _ ⟨xs, rfl, h⟩
  have positive : (P N).deadlock = true → 0 < cap := by
    intro d
    simp [d] at live
    omega
  obtain ⟨ws, eq, dl, next⟩ := moves pack N cap pos r _ positive checked xs h
  have holds := tested xs
  rw [show ile (.ofNat xs.length) (.ofNat cap) = true from Sym.ile_iff.mpr (Int.ofNat_le.mpr h.1)] at holds
  have pass : nice (P N).prog (P N).invariants (pack xs) = true := by
    unfold nice
    rw [only, List.all_cons, holds]
    rfl
  refine ⟨ws, look_nice (fun b => by rw [unbounded] at b; cases b) z dl pass ((step xs).trans eq), next⟩

end F0.V11.Family.Sets

namespace F0.V11.Family.Sets
open Lean Meta

deriving instance ToExpr for Update
deriving instance ToExpr for Test
deriving instance ToExpr for Rule

/-- A proposal only. The kernel compares the full evaluation, so operand
positions, constants, projections and argument passing cannot be guessed. -/
private def testOf : Core → Option Test
  | .op .mem _ => some .member
  | .op (.rel .lt) _ => some .space
  | .op .not [t] => (testOf t).map .neg
  | .ite (.lit (.bool true)) t _ => testOf t
  | .ite (.lit (.bool false)) _ e => testOf e
  | _ => none

private def updateOf : Core → Option Update
  | .con 0 [e] => updateOf e
  | .op .union _ => some .add
  | .op .diff _ => some .remove
  | .var _ | .op (.proj _) _ => some .keep
  | .lit (.list []) | .lit (.con 0 [.list []]) => some .clear
  | _ => none

private def ruleOf (ts : List Act) : Nat → Act → Option Rule
  | 0, _ => none
  | n + 1, a => do
    let go := ruleOf ts n
    match a with
    | .ret e => return .ret (← updateOf e)
    | .call i _ => go (← nth ts i)
    | .require c a => return .branch (← testOf c) (← go a) .stop
    | .ite c a b => return .branch (← testOf c) (← go a) (← go b)
    | .arms arms => return (← arms.mapM go).foldr Rule.both .stop
    | _ => none

def record (xs : List V) : V := .con 0 [.list xs]

def prove (ns : Name) (p : Program) : MetaM Unit := do
  let [i] := p.invariants | throwError "expected one declared set bound"
  let some (.op (.rel .le) [.op .len _, .lit (.int (.ofNat cap))]) := nth p.prog.funcs i
    | throwError "expected a declared upper bound on set cardinality"
  let some (.any _ body) := nth p.prog.acts p.next | throwError "expected an atom choice"
  let some r := ruleOf p.prog.acts depth body | throwError "unsupported set guard or update"
  unless r.valid p.deadlock do throwError "a set update may exceed the bound or leave no step"
  let (P, K, init) := (mkConst (ns ++ `program), mkConst (ns ++ `constraints), mkConst (ns ++ `start))
  let proof ← withLocalDeclD `N (mkConst ``Nat) fun N => do
    withLocalDeclD `pos (← mkAppM ``LT.lt #[mkNatLit 0, N]) fun pos => do
      let mut term := mkAppN (mkConst ``safe) #[P, K, init, toExpr i, mkConst ``record, toExpr cap, toExpr r, N, pos]
      let mut ty ← inferType term
      while ty.isForall do
        let rhs := ty.bindingDomain!
        let h ← forallTelescope rhs fun args eq => do mkLambdaFVars args (← evaluated eq)
        term := mkApp term h
        ty := ty.bindingBody!.instantiate1 h
      mkLambdaFVars #[N, pos] term
  declare (ns ++ `safe) (← safeGoal P K init) proof true
  logInfo m!"symbolic-preservation (set bound={cap})"

end F0.V11.Family.Sets
