import V11OrbitTransport
import V11Replay

/-!
# Certificates over least representatives

A certificate for `SafeO` is a tree of representatives, one for each orbit. With each representative
comes one permutation for each raw successor, which renames the successor to a representative. The
kernel checks that

- each start, renamed by its permutation, is a representative, and every renaming of a start is a start;
- each representative has the shape of the state and is the least of its renamings, in the order of values;
- `lookO` has an answer for it, so no renaming changes the raw successors or the failure, and it does
  not fail;
- each permutation is one, and the renamed successor is a representative;
- all orbits together have at most `stateCap` states. The representatives alone are never counted.

A counterexample is a list of representatives and permutations. `lift` composes the permutations and
gives the trace of the unreduced graph, which the ordinary `broken` then replays.
-/

namespace F0.V11
open SourceSem (Res Gap Pred Verdict Failure isGap firstIndex)

/-! ## One state -/

/-- Fuel under the call that `transition` and `slots` make. -/
def inner : Nat := budget - 1

def predO (G : Group) (p : Program) (s : Shape) (v : V) (f : Nat) : Pred :=
  match nth p.prog.funcs f with
  | some b => predOf (bare_ ((interpO G p.prog inner).ev [(s, v)] b))
  | none => .gap (.frame "function")

def rangeOf (p : Program) (v : V) : Pred :=
  predOf ((within p.prog.defs typeDepth p.state v).bind fun b => .ok (.bool b))

/-- The range check, if every renaming of the state gives the same answer. -/
def rangeO (G : Group) (p : Program) (s : Shape) (v : V) : Pred :=
  let r := rangeOf p v
  if G.elems.all fun σ => decide (rangeOf p (s.ren (act σ) v) = r) then r else .gap (.frame "range")

def slotsO (G : Group) (p : Program) (s : Shape) (v : V) : List Pred :=
  (if p.bounded then [rangeO G p s v] else []) ++ p.invariants.map (predO G p s v)

/-- The part of `Program.look` after the evaluation. -/
def settle (p : Program) (ps : List Pred) (fault stuck : Bool) (ends : Nat → Pred) : Res (Option Failure) :=
  if fault then .ok (some .stepFault) else
  match firstIndex (· == .verdict .faults) 0 ps with
  | some i => .ok (some (.predicateFault i))
  | none => match firstIndex (· == .verdict .fails) 0 ps with
    | some i => .ok (some (.predicateFalse i))
    | none => match p.terminal with
      | none => .ok (if p.deadlock && stuck then some .deadlock else none)
      | some t => if !(p.deadlock && stuck) then .ok none else
        match ends t with
        | .verdict .holds => .ok none
        | .verdict .fails => .ok (some .deadlock)
        | .verdict .faults => .ok (some (.predicateFault ps.length))
        | .gap g => .gap g

/-- The successors as states: each may be read at the shape of the state, and fits it. -/
def statesO (G : Group) (s : Shape) (qs : List SV) : Option (List V) :=
  if qs.all fun q => castable G q.1 s q.2 && s.fits G.size q.2 then some (qs.map (·.2)) else none

/-- `Program.look` with an answer only if it is the renamed one at every renaming of the state. -/
def lookO (G : Group) (p : Program) (s : Shape) (v : V) : Res (List V × Option Failure) :=
  match nth p.prog.acts p.next with
  | none => bad "action"
  | some b => match (interpO G p.prog inner).rn [(s, v)] b with
    | .gap g => .gap g
    | .done qs fault => match statesO G s qs with
      | none => bad "successor"
      | some ws =>
        let ps := slotsO G p s v
        if ps.any isGap then match ps.find? isGap with
          | some (.gap g) => .gap g
          | _ => bad "slot"
        else
          (settle p ps fault ws.isEmpty (predO G p s v)).bind fun f => .ok (ws, f)

theorem call_eval (p : Prog) (f : Nat) (x : V) : eval p budget [] (.call f [.lit x]) =
    match nth p.funcs f with | some b => (interp p inner).ev [x] b | none => bad "function" := rfl

theorem call_run (p : Prog) (f : Nat) (x : V) : run p budget [] (.call f [.lit x]) =
    match nth p.acts f with | some b => (interp p inner).rn [x] b | none => .gap (.frame "action") := rfl

theorem predOf_sim {σ r r'} (h : Sim (Ren σ) r r') {w} (e : predOf (bare_ r) = .verdict w) :
    predOf r' = .verdict w := by
  cases r with
  | ok q =>
    obtain ⟨v, rfl, r⟩ := h
    obtain ⟨s, x⟩ := q
    cases x with
    | bool b => simp only [Ren, SV.ren, ren_bool] at r; subst r; exact e
    | _ => cases e
  | fault => cases h; exact e
  | gap g => cases e

section
variable {G : Group} {σ : List Nat} (i : In G σ) {p : Program} {s : Shape} {v : V}
include i

theorem predO_ren {f w} (e : predO G p s v f = .verdict w) :
    predOf (eval p.prog budget [] (.call f [.lit (s.ren (act σ) v)])) = .verdict w := by
  rw [call_eval]
  unfold predO at e
  split at e
  · rename_i b h
    exact predOf_sim ((interp_ren i p.prog inner).ev [(s, v)] b) e
  · cases e

theorem slotsO_ren (e : (slotsO G p s v).any isGap = false) :
    p.slots (s.ren (act σ) v) = slotsO G p s v := by
  unfold slotsO at *
  rw [List.any_append, Bool.or_eq_false_iff] at e
  unfold Program.slots
  congr 1
  · split
    · rename_i b
      rw [ite_eq_left b] at e
      have e := e.1
      simp only [List.any_cons, List.any_nil, Bool.or_false] at e
      unfold rangeO at e ⊢
      dsimp only at e ⊢
      split
      · rename_i all
        exact congrArg (· :: []) (of_decide_eq_true (List.all_eq_true.mp all σ i.mem))
      · rename_i no
        rw [ite_eq_right no] at e
        cases e
    · rfl
  · refine List.map_congr_left fun f m => ?_
    have := (List.any_eq_false.mp e.2) _ (List.mem_map_of_mem m)
    cases h : predO G p s v f with
    | verdict w => exact predO_ren i h
    | gap g => rw [h] at this; exact absurd rfl this

theorem settle_ren {ps fault stuck f} (e : settle p ps fault stuck (predO G p s v) = .ok f) :
    settle p ps fault stuck
      (fun t => predOf (eval p.prog budget [] (.call t [.lit (s.ren (act σ) v)]))) = .ok f := by
  unfold settle at e ⊢
  cases fault with
  | true => exact e
  | false =>
    simp only [Bool.false_eq_true, ite_false] at e ⊢
    cases a : firstIndex (· == .verdict .faults) 0 ps with
    | some j => simp only [a] at e ⊢; exact e
    | none =>
      simp only [a] at e ⊢
      cases b : firstIndex (· == .verdict .fails) 0 ps with
      | some j => simp only [b] at e ⊢; exact e
      | none =>
        simp only [b] at e ⊢
        cases c : p.terminal with
        | none => simp only [c] at e ⊢; exact e
        | some t =>
          simp only [c] at e ⊢
          cases d : p.deadlock && stuck with
          | false => simp only [d] at e ⊢; exact e
          | true =>
            simp only [d, Bool.not_true, Bool.false_eq_true, ite_false] at e ⊢
            cases h : predO G p s v t with
            | gap g => rw [h] at e; cases e
            | verdict w =>
              rw [h] at e
              simp only [predO_ren i h]
              cases w <;> exact e

end

theorem look_settle {p : Program} {x ws fault ps} (t : p.transition x = .done ws fault)
    (sl : p.slots x = ps) (g : ps.any isGap = false) :
    p.look x = (settle p ps fault ws.isEmpty
      (fun t => predOf (eval p.prog budget [] (.call t [.lit x])))).bind fun f => .ok (ws, f) := by
  have none_ : ps.find? isGap = none := by
    rw [List.find?_eq_none]
    exact fun q m => List.any_eq_false.mp g q m
  unfold Program.look settle
  simp only [t, sl, none_]
  cases fault with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    cases firstIndex (· == .verdict .faults) 0 ps with
    | some j => rfl
    | none => cases firstIndex (· == .verdict .fails) 0 ps with
      | some j => rfl
      | none => cases p.terminal with
        | none => rfl
        | some t => cases p.deadlock && ws.isEmpty with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ite_false]
            split <;> simp_all [Res.bind]

/-- **Equivariance of one state.** Where `lookO` has an answer, the ordinary `look` at any renaming of the
state gives the renamed raw successors, in some order, and the same failure. -/
theorem lookO_ren {G σ} (i : In G σ) {p : Program} {s : Shape} {v ws f}
    (e : lookO G p s v = .ok (ws, f)) :
    (∃ zs, p.look (s.ren (act σ) v) = .ok (zs, f) ∧ ∀ x, x ∈ zs ↔ x ∈ ws.map (s.ren (act σ))) ∧
      ∀ w ∈ ws, s.fits G.size w = true := by
  unfold lookO at e
  split at e
  · cases e
  rename_i b nx
  split at e
  · cases e
  rename_i qs fault r
  split at e
  · cases e
  rename_i us st
  dsimp only at e
  split at e
  · split at e <;> cases e
  rename_i gap
  have gap : (slotsO G p s v).any isGap = false := by simpa using gap
  cases se : settle p (slotsO G p s v) fault us.isEmpty (predO G p s v) with
  | fault => rw [se] at e; cases e
  | gap g => rw [se] at e; cases e
  | ok f' =>
    rw [se] at e
    cases e
    unfold statesO at st
    split at st
    · rename_i all
      cases st
      have all := fun q m => (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp all q m : _ ∧ _)
      have run := (interp_ren i p.prog inner).rn [(s, v)] b
      rw [r] at run
      obtain ⟨zs, run, mem⟩ := run
      have tr : p.transition (s.ren (act σ) v) = .done zs fault := by
        unfold Program.transition
        rw [call_run, nx]
        exact run
      have same : rens σ qs = (qs.map (·.2)).map (s.ren (act σ)) := by
        rw [List.map_map]
        exact List.map_congr_left fun q m => castable_ren i (all q m).1
      rw [same] at mem
      have stuck : zs.isEmpty = (qs.map (·.2)).isEmpty := isEmpty_congr (by
        rw [← List.map_eq_nil_iff (l := qs.map (·.2)) (f := s.ren (act σ))]
        simp only [List.eq_nil_iff_forall_not_mem, mem])
      refine ⟨⟨zs, ?_, mem⟩, fun w m => ?_⟩
      · rw [look_settle tr (slotsO_ren i gap) gap, stuck, settle_ren i se]
        rfl
      · obtain ⟨q, k, rfl⟩ := List.mem_map.mp m
        exact (all q k).2
    · cases st

/-! ## Permutations of a certificate -/

/-- The check on every permutation that a certificate gives. -/
def bijective (n : Nat) (σ : List Nat) : Bool := σ.isPerm (List.range n)

theorem bijective_perm {n σ} (h : bijective n σ = true) : σ.Perm (List.range n) := List.isPerm_iff.mp h

theorem in_group {n σ} (h : σ.Perm (List.range n)) : In (.of n) σ := ⟨rfl, h⟩

/-- No renaming of the state is before it in the order of values. -/
def least (G : Group) (s : Shape) (v : V) : Bool :=
  G.elems.all fun σ => match V.cmp (s.ren (act σ) v) v with | .lt => false | _ => true

/-- The states that the renamings make of one, each once. -/
def orbit (G : Group) (s : Shape) (v : V) : List V := toSet (G.elems.map fun σ => s.ren (act σ) v)

theorem mem_orbit {n σ} (h : σ.Perm (List.range n)) {s : Shape} {v} :
    s.ren (act σ) v ∈ orbit (.of n) s v :=
  mem_toSet.mpr (List.mem_map.mpr ⟨σ, mem_perms.mpr h, rfl⟩)

/-- Two least states in one orbit are the same, so an orbit has one representative. -/
theorem least_unique {n σ} (h : σ.Perm (List.range n)) {s : Shape} {v} (fv : s.fits n v = true)
    (a : least (.of n) s v = true) (b : least (.of n) s (s.ren (act σ) v) = true) :
    s.ren (act σ) v = v := by
  have a := List.all_eq_true.mp a σ (mem_perms.mpr h)
  have b := List.all_eq_true.mp b (undo σ) (mem_perms.mpr (undo_perm h))
  rw [ren_undo h fv, ← cmp_swap] at b
  cases c : V.cmp (s.ren (act σ) v) v with
  | lt => rw [c] at a; cases a
  | eq => exact cmp_eq.mp c
  | gt => rw [c] at b; cases b

/-! ## The closed set -/

inductive Reps where
  | leaf
  /-- A representative with a permutation for each raw successor, in the order of `lookO`. -/
  | node (l : Reps) (v : V) (moves : List (List Nat)) (r : Reps)
  deriving Inhabited

def Reps.has (v : V) : Reps → Bool
  | .leaf => false
  | .node l w _ r => match V.cmp v w with | .lt => l.has v | .eq => true | .gt => r.has v

def Reps.Mem (v : V) : Reps → Prop
  | .leaf => False
  | .node l w _ r => l.Mem v ∨ v = w ∨ r.Mem v

def Reps.every (f : V → List (List Nat) → Bool) : Reps → Bool
  | .leaf => true
  | .node l v m r => l.every f && (f v m && r.every f)

def Reps.list : Reps → List V
  | .leaf => []
  | .node l v _ r => l.list ++ v :: r.list

theorem Reps.mem_of_has {v : V} : ∀ {t : Reps}, t.has v = true → t.Mem v
  | .node l w _ r, h => by
    unfold Reps.has at h
    split at h
    · exact .inl (mem_of_has h)
    · rename_i e; exact .inr (.inl (cmp_eq.mp e))
    · exact .inr (.inr (mem_of_has h))

theorem Reps.mem_list {v : V} : ∀ {t : Reps}, t.Mem v → v ∈ t.list
  | .node l w _ r, h => by
    simp only [Reps.list, List.mem_append, List.mem_cons]
    rcases h with h | h | h
    · exact .inl (mem_list h)
    · exact .inr (.inl h)
    · exact .inr (.inr (mem_list h))

theorem Reps.every_mem {f} {v : V} : ∀ {t : Reps}, t.every f = true → t.Mem v → ∃ m, f v m = true
  | .node l w _ r, h, m => by
    simp only [Reps.every, Bool.and_eq_true] at h
    rcases m with m | rfl | m
    · exact every_mem h.1 m
    · exact ⟨_, h.2.1⟩
    · exact every_mem h.2.2 m

/-- Each state, renamed by its permutation, is a representative. -/
def carried (G : Group) (s : Shape) (all : Reps) : List V → List (List Nat) → Bool
  | [], [] => true
  | w :: ws, σ :: σs => bijective G.size σ && (all.has (s.ren (act σ) w) && carried G s all ws σs)
  | _, _ => false

def goodO (G : Group) (p : Program) (s : Shape) (all : Reps) (v : V) (moves : List (List Nat)) : Bool :=
  s.fits G.size v && (least G s v && match lookO G p s v with
    | .ok (ws, none) => carried G s all ws moves
    | _ => false)

/-- Every renaming of a start is a start. -/
def closedStarts (G : Group) (p : Program) (s : Shape) : Bool :=
  p.starts.all fun v => s.fits G.size v && G.elems.all fun σ => mem (s.ren (act σ) v) p.starts

/-- The number of concrete states, over all orbits. -/
def concrete (G : Group) (s : Shape) (all : Reps) : Nat :=
  all.list.foldr (fun v n => (orbit G s v).length + n) 0

def closedO (n : Nat) (p : Program) (s : Shape) (all : Reps) (moves : List (List Nat)) (count : Nat) : Bool :=
  let G := Group.of n
  closedStarts G p s && (carried G s all p.starts moves && (all.every (goodO G p s all) &&
    (Nat.beq (concrete G s all) count && Nat.ble count stateCap)))

theorem carried_mem {n s all} : ∀ {ws σs}, carried (.of n) s all ws σs = true → ∀ w ∈ ws,
    ∃ σ, σ.Perm (List.range n) ∧ all.Mem (s.ren (act σ) w)
  | [], _, _, _, m => by cases m
  | w :: ws, [], h, _, _ => by cases h
  | w :: ws, σ :: σs, h, x, m => by
    simp only [carried, Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨σ, bijective_perm h.1, Reps.mem_of_has h.2.1⟩
    · exact carried_mem h.2.2 x m

section
variable {n : Nat} {p : Program} {s : Shape}

/-- The successors and the failure at a renaming of a state that `lookO` answers. -/
theorem edges_ren {v ws f} (e : lookO (.of n) p s v = .ok (ws, f)) {σ} (h : σ.Perm (List.range n)) :
    (∀ x, x ∈ p.edges (s.ren (act σ) v) ↔ ∃ w ∈ ws, s.ren (act σ) w = x) ∧
      p.diagnostic (s.ren (act σ) v) = .ok f := by
  obtain ⟨⟨zs, l, mem⟩, _⟩ := lookO_ren (in_group h) e
  constructor
  · intro x
    simp only [Program.edges, l, mem_dedup, mem, List.mem_map]
  · simp only [Program.diagnostic, l]

theorem lookO_fits {v ws f} (e : lookO (.of n) p s v = .ok (ws, f)) : ∀ w ∈ ws, s.fits n w = true :=
  (lookO_ren (in_group (n := n) (List.Perm.refl _)) e).2

theorem closedStarts_ren (h : closedStarts (.of n) p s = true) {v} (m : v ∈ p.starts) :
    s.fits n v = true ∧ ∀ σ, σ.Perm (List.range n) → s.ren (act σ) v ∈ p.starts := by
  have := List.all_eq_true.mp h v m
  rw [Bool.and_eq_true] at this
  exact ⟨this.1, fun σ q => mem_iff.mp (List.all_eq_true.mp this.2 σ (mem_perms.mpr q))⟩

variable {all : Reps} {moves : List (List Nat)} {count : Nat}

/-- **Closure modulo renaming.** Every reachable state is a renaming of a representative. -/
theorem covered (h : closedO n p s all moves count = true) {v} (r : Reached p v) :
    ∃ u σ, all.Mem u ∧ σ.Perm (List.range n) ∧ s.fits n u = true ∧ v = s.ren (act σ) u := by
  simp only [closedO, Bool.and_eq_true] at h
  obtain ⟨cs, st, body, _⟩ := h
  have fit : ∀ {u}, all.Mem u → s.fits n u = true ∧ ∃ ws m, lookO (.of n) p s u = .ok (ws, none) ∧
      carried (.of n) s all ws m = true := fun m => by
    obtain ⟨m, g⟩ := Reps.every_mem body m
    simp only [goodO, Bool.and_eq_true] at g
    refine ⟨g.1, ?_⟩
    have g := g.2.2
    split at g
    · rename_i ws e; exact ⟨ws, m, e, g⟩
    · cases g
  induction r with
  | start m =>
    obtain ⟨τ, q, m'⟩ := carried_mem st _ m
    exact ⟨_, undo τ, m', undo_perm q, (fit m').1, (ren_undo q (closedStarts_ren cs m).1).symm⟩
  | step _ e ih =>
    obtain ⟨u, σ, m, q, fu, rfl⟩ := ih
    obtain ⟨_, ws, ms, l, c⟩ := fit m
    obtain ⟨w, mw, rfl⟩ := ((edges_ren l q).1 _).mp e
    obtain ⟨τ, q', m'⟩ := carried_mem c w mw
    refine ⟨_, after σ (undo τ), m', after_perm q (undo_perm q'), (fit m').1, ?_⟩
    rw [ren_after (undo_perm q') (fit m').1, ren_undo q' (lookO_fits l w mw)]

theorem closedO_sound (h : closedO n p s all moves count = true) :
    p.Safe ∧ Symmetric p n s ∧ Few p count := by
  have cover := fun {v} (r : Reached p v) => covered h r
  have h' := h
  simp only [closedO, Bool.and_eq_true] at h'
  obtain ⟨cs, st, body, total, cap⟩ := h'
  have look : ∀ {u}, all.Mem u → ∃ ws, lookO (.of n) p s u = .ok (ws, none) := fun m => by
    obtain ⟨m, g⟩ := Reps.every_mem body m
    simp only [goodO, Bool.and_eq_true] at g
    have g := g.2.2
    split at g
    · rename_i ws e; exact ⟨ws, e⟩
    · cases g
  have clean : ∀ v, Reached p v → p.diagnostic v = .ok none := fun v r => by
    obtain ⟨u, σ, m, q, _, rfl⟩ := cover r
    obtain ⟨ws, l⟩ := look m
    exact (edges_ren l q).2
  have fits : ∀ v, Reached p v → s.fits n v = true := fun v r => by
    obtain ⟨u, σ, _, q, f, rfl⟩ := cover r
    exact fits_ren (act_undoes q) s u f
  have steps : ∀ τ, τ.Perm (List.range n) → ∀ v, Reached p v →
      ∀ w, w ∈ p.edges (s.ren (act τ) v) ↔ ∃ u ∈ p.edges v, s.ren (act τ) u = w := by
    intro τ q v r w
    obtain ⟨u, σ, m, q', f, rfl⟩ := cover r
    obtain ⟨ws, l⟩ := look m
    have fw := lookO_fits l
    rw [← ren_after q' f, (edges_ren l (after_perm q q')).1]
    constructor
    · rintro ⟨x, mx, rfl⟩
      exact ⟨_, ((edges_ren l q').1 _).mpr ⟨x, mx, rfl⟩, (ren_after q' (fw x mx)).symm⟩
    · rintro ⟨y, my, rfl⟩
      obtain ⟨x, mx, rfl⟩ := ((edges_ren l q').1 _).mp my
      exact ⟨x, mx, ren_after q' (fw x mx)⟩
  have reached : ∀ τ, τ.Perm (List.range n) → ∀ v, Reached p v → Reached p (s.ren (act τ) v) := by
    intro τ q v r
    induction r with
    | start m => exact .start ((closedStarts_ren cs m).2 τ q)
    | step r e ih => exact .step ih ((steps τ q _ r _).mpr ⟨_, e, rfl⟩)
  refine ⟨clean, ⟨fits, fun τ q v m => (closedStarts_ren cs m).2 τ q, reached, steps, ?_⟩, ?_⟩
  · intro τ q v r
    rw [clean _ (reached τ q v r), clean v r]
  · refine ⟨Nat.le_of_ble_eq_true cap, all.list.flatMap (orbit (.of n) s), ?_, fun v r => ?_⟩
    · rw [← Nat.eq_of_beq_eq_true total]
      unfold concrete
      induction all.list with
      | nil => rfl
      | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.foldr_cons, ih]
    · obtain ⟨u, σ, m, q, _, rfl⟩ := cover r
      exact List.mem_flatMap.mpr ⟨u, Reps.mem_list m, mem_orbit q⟩

end

/-- A closed set of representatives proves `SafeO`. -/
theorem safeO {g m scope p k n s all moves count} (bound : BoundO g m scope ⟨⟨p, []⟩, k, n, s⟩)
    (h : closedO n p s all moves count = true) : SafeO g m scope count :=
  have ⟨a, b, c⟩ := closedO_sound h
  ⟨_, bound, ⟨a, b, c⟩⟩

/-! ## Counterexamples -/

/-- One state of a reduced trace: a representative, and the permutation that renamed the start, or the
raw successor of the representative before it, to this one. -/
structure Hop where
  rep : V
  perm : List Nat

/-- The state before it was renamed. -/
def Hop.raw (s : Shape) (h : Hop) : V := s.ren (act (undo h.perm)) h.rep

def Hop.ok (n : Nat) (s : Shape) (h : Hop) : Bool :=
  bijective n h.perm && (s.fits n h.rep && least (.of n) s h.rep)

/-- The permutations of the unreduced states, last state first. Each is composed from those before. -/
def composed (n : Nat) : List Hop → List (List Nat)
  | [] => []
  | [h] => [undo h.perm]
  | h :: rest => match composed n rest with
    | ρ :: ρs => after ρ (undo h.perm) :: ρ :: ρs
    | [] => []

/-- **The lifted trace**: each representative renamed by its composed permutation, last state first. -/
def lift (n : Nat) (s : Shape) (hs : List Hop) : List V :=
  (hs.zip (composed n hs)).map fun (h, ρ) => s.ren (act ρ) h.rep

/-- The reduced trace runs from a start through raw steps, and no state on it fails. -/
def legalO (n : Nat) (p : Program) (s : Shape) : List Hop → Bool
  | [] => false
  | [h] => h.ok n s && mem (h.raw s) p.starts
  | h :: k :: rest => legalO n p s (k :: rest) && (h.ok n s && match lookO (.of n) p s k.rep with
    | .ok (ws, none) => mem (h.raw s) ws
    | _ => false)

/-- And its last state fails with `f`. -/
def brokenO (n : Nat) (p : Program) (s : Shape) (hs : List Hop) (f : Failure) : Bool :=
  closedStarts (.of n) p s && (legalO n p s hs && match hs with
    | [] => false
    | h :: _ => match lookO (.of n) p s h.rep with
      | .ok (_, some g) => decide (g = f)
      | _ => false)

section
variable {n : Nat} {p : Program} {s : Shape}

theorem Hop.ok_iff {h : Hop} (k : h.ok n s = true) : h.perm.Perm (List.range n) ∧ s.fits n h.rep = true := by
  simp only [Hop.ok, Bool.and_eq_true] at k
  exact ⟨bijective_perm k.1, k.2.1⟩

/-- Every renaming of the lifted trace is a path, and clean before its last state. -/
theorem legalO_sound (cs : closedStarts (.of n) p s = true) : ∀ {h rest}, legalO n p s (h :: rest) = true →
    ∃ ρ ρs, composed n (h :: rest) = ρ :: ρs ∧ ρ.Perm (List.range n) ∧ s.fits n h.rep = true ∧
      ∀ τ, τ.Perm (List.range n) →
        p.path ((lift n s (h :: rest)).map (s.ren (act τ))) ∧
        ∀ v ∈ (lift n s (h :: rest)).tail.map (s.ren (act τ)), p.diagnostic v = .ok none
  | h, [], l => by
    simp only [legalO, Bool.and_eq_true] at l
    obtain ⟨q, f⟩ := Hop.ok_iff l.1
    exact ⟨_, _, rfl, undo_perm q, f, fun τ t =>
      ⟨(closedStarts_ren cs (mem_iff.mp l.2)).2 τ t, by simp [lift, composed]⟩⟩
  | h, k :: rest, l => by
    simp only [legalO, Bool.and_eq_true] at l
    obtain ⟨q, f⟩ := Hop.ok_iff l.2.1
    obtain ⟨ρ, ρs, e, r, fk, all⟩ := legalO_sound cs l.1
    have c : composed n (h :: k :: rest) = after ρ (undo h.perm) :: ρ :: ρs := by
      rw [composed, e]
      nofun
    have here : lift n s (k :: rest) = s.ren (act ρ) k.rep ::
        (rest.zip ρs).map fun (h, ρ) => s.ren (act ρ) h.rep := by
      simp only [lift, e, List.zip_cons_cons, List.map_cons]
    have next : lift n s (h :: k :: rest) =
        s.ren (act (after ρ (undo h.perm))) h.rep :: lift n s (k :: rest) := by
      rw [here]
      simp only [lift, c, List.zip_cons_cons, List.map_cons]
    have g := l.2.2
    split at g
    · rename_i ws look
      refine ⟨_, _, c, after_perm r (undo_perm q), f, fun τ t => ?_⟩
      obtain ⟨path, clean⟩ := all τ t
      have m := mem_iff.mp g
      have fw := lookO_fits look _ m
      obtain ⟨edges, diag⟩ := edges_ren look (after_perm t r)
      rw [ren_after r fk] at edges diag
      rw [next]
      refine ⟨?_, ?_⟩
      · rw [here] at path ⊢
        refine ⟨path, (edges _).mpr ⟨_, m, ?_⟩⟩
        rw [ren_after r fw, ren_after (undo_perm q) f]
        rfl
      · rw [here] at clean ⊢
        intro v m
        rcases List.mem_cons.mp m with rfl | m
        · exact diag
        · exact clean v m
    · cases g

/-- **Lifting.** The lifted trace fails on the unreduced graph as stated, and so does each renaming. -/
theorem brokenO_sound {hs f} (h : brokenO n p s hs f = true) :
    ∀ τ, τ.Perm (List.range n) → p.Violation ((lift n s hs).map (s.ren (act τ))) f := by
  simp only [brokenO, Bool.and_eq_true] at h
  obtain ⟨cs, l, last⟩ := h
  cases hs with
  | nil => cases last
  | cons h rest =>
    obtain ⟨ρ, ρs, e, r, fk, all⟩ := legalO_sound cs l
    dsimp only at last
    split at last
    · rename_i ws g look
      cases of_decide_eq_true last
      intro τ t
      obtain ⟨path, clean⟩ := all τ t
      have diag := (edges_ren look (after_perm t r)).2
      rw [ren_after r fk] at diag
      have here : lift n s (h :: rest) = s.ren (act ρ) h.rep ::
          (rest.zip ρs).map fun (h, ρ) => s.ren (act ρ) h.rep := by
        simp only [lift, e, List.zip_cons_cons, List.map_cons]
      rw [here] at path clean ⊢
      exact ⟨path, clean, diag⟩
    · cases last

end

/-- A reduced counterexample proves `ViolationO` for the trace `tr`. The trace must be the lifted one, and
the ordinary evaluator replays it on the unreduced graph. -/
theorem violationO {g m scope p k n s hs tr f} (bound : BoundO g m scope ⟨⟨p, []⟩, k, n, s⟩)
    (reduced : brokenO n p s hs f = true) (lifted : lift n s hs = tr) (replay : broken p tr f = true) :
    ViolationO g m scope tr f :=
  ⟨_, bound, ⟨broken_sound replay, Context.passes_nil (broken_sound replay)⟩,
    lifted ▸ brokenO_sound reduced⟩

end F0.V11
