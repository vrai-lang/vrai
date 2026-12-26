import NumberSafe
import CountRead
import SymEdge

/-!
# Steps for every number of a domain

A step property is a function of two states. The table of a model has it as one more function, and here one more about two pairs, which
`SymEdge` follows from an arbitrary pair of the invariant. Both pairs have the same number, since a step leaves it alone.

`Matches` says that what `count_read` gives for each number is one lifted program and one lifted table, and `safe_for` that the checks
of those two are safety and the step properties for each number of the domain, which is all that `CountClaim` asks.
-/

namespace F0.V11.Number
open SourceSem (Res Gap)
open F0.V11.Sym
open F0.V11.Count (Starts SafeFor started)

/-- A function of two states, asked of two pairs. The last argument is local 0. -/
def asksEdge (i : Nat) : Core := .call i [.op (.proj 0) [.var 1], .op (.proj 1) [.var 1], .op (.proj 1) [.var 0]]

/-- The table over pairs. -/
def Lifted.judging (t : Lifted) : Program :=
  { t.base with prog := pairedProg t.base.prog t.base.next t.init ((List.range t.base.prog.funcs.length).map asksEdge) }

/-- The same properties, about pairs. -/
def Lifted.overPairs (t : Lifted) (ks : List StepProperty) : List StepProperty :=
  let k := t.base.prog.funcs.length
  ks.map fun p => { p with pred := k + k + p.pred }

/-- Each property takes two states. -/
def Lifted.judges (t : Lifted) (ks : List StepProperty) : Bool :=
  ks.all fun k => takes t.ar.funcs 2 k.pred && Nat.blt k.pred t.base.prog.funcs.length

def Lifted.edges (l t : Lifted) (ks : List StepProperty) : StepContext := ⟨l.wrapped, t.judging, none, t.overPairs ks⟩

section
variable {n : Int} {u w : V}

theorem edge_eval {p : Prog} {next init m i a b} (lt : i < p.funcs.length) :
    eval (pairedProg p next init ((List.range p.funcs.length).map asksEdge)) (m + 4) []
      (.call (p.funcs.length + p.funcs.length + i) [.lit (pair a u), .lit (pair b w)]) =
    eval (pairedProg p next init ((List.range p.funcs.length).map asksEdge)) (m + 3) [] (.call i [.lit (.int a), .lit u, .lit w]) := by
  generalize e : pairedProg p next init ((List.range p.funcs.length).map asksEdge) = P
  have at_ : nth P.funcs (p.funcs.length + p.funcs.length + i) = some (asksEdge i) := by
    rw [← e, more_at, Sym.nth_get, List.getElem?_map, List.getElem?_range lt]
    rfl
  change evCall P (eval P (m + 3)) [] _ [.lit (pair a u), .lit (pair b w)] = _
  unfold evCall
  rw [show evals (eval P (m + 3) []) [.lit (pair a u), .lit (pair b w)] = .ok [pair a u, pair b w] from
    evals_lits (us := [pair a u, pair b w])]
  simp only [Res.bind, at_]
  rfl

theorem judged_pair {t : Lifted} {q : Program} (d : t.at n = some q) {ks} (ok : t.judges ks = true) {k} (m : k ∈ ks)
    (h : t.judging.holds (t.base.prog.funcs.length + t.base.prog.funcs.length + k.pred) [pair n u, pair n w] = .ok true) :
    q.holds k.pred [u, w] = .ok true := by
  have one := List.all_eq_true.mp ok k m
  simp only [Bool.and_eq_true] at one
  obtain ⟨two, lt⟩ := one
  have lt := Nat.le_of_ble_eq_true lt
  have run_ : eval t.judging.prog budget [] (.call (t.base.prog.funcs.length + t.base.prog.funcs.length + k.pred)
      [.lit (pair n u), .lit (pair n w)]) = .ok (.bool true) := by
    unfold Program.holds at h
    change (match eval t.judging.prog budget [] (.call _ [.lit (pair n u), .lit (pair n w)]) with
      | .ok (.bool b) => Res.ok b
      | .ok _ => .gap (.frame "constraint value")
      | .fault => .fault
      | .gap g => .gap g) = _ at h
    split at h <;> first | contradiction | (rename_i e; injection h with h; rw [e, h])
  have dropped : Drops n t.ar t.judging.prog q.prog := by
    unfold Lifted.at at d
    obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.mp d
    refine Drops.paired ?_
    unfold Lifted.retyped
    split
    · exact (dropProg_drops e).with_defs _
    · exact dropProg_drops e
  have back := call_drops (m := budget - 4 + 1) (vs := [u, w]) dropped (takes_iff two)
    ((edge_eval (m := budget - 4) lt).symm.trans run_) nofun
  have back : eval q.prog budget [] (.call k.pred ([u, w].map .lit)) = .ok (.bool true) :=
    Sym.eval_mono (n := budget - 4 + 3) (by decide) back nofun
  simp only [Program.holds, back]

theorem scan_each {p : Program} {e : Edge} : ∀ {ks : List StepProperty}, p.scan e ks = .ok none →
    ∀ k ∈ ks, p.holds k.pred [e.source, e.target] = .ok true
  | [], _, _, m => by cases m
  | k :: ks, h, j, m => by
    simp only [Program.scan] at h
    split at h
    · cases h
    · split at h <;> try (first | contradiction | (injection h with h; cases h; done))
      rename_i yes
      rcases List.mem_cons.mp m with rfl | m
      · exact yes
      · exact scan_each h j m

/-- A step of pairs that owes nothing is a step of states that owes nothing. -/
theorem judge_pair {l t : Lifted} {s : StepContext} (d : t.at n = some s.table) (ok : t.judges s.properties = true)
    (h : (l.edges t s.properties).judge ⟨pair n u, pair n w⟩ = .ok none) : s.judge ⟨u, w⟩ = .ok none := by
  unfold StepContext.judge at h ⊢
  split
  · rfl
  · rename_i no
    split at h
    · rename_i same
      have same := same_iff.mp same
      injection same with _ same
      injection same with _ same
      injection same with same _
      exact absurd (same_iff.mpr same) no
    · exact scan_all fun k m => judged_pair d ok m (scan_each h _ (List.mem_map_of_mem m))

end

/-! ## All numbers of a domain -/

/-- What the reader makes of each number is one lifted program and one lifted table. -/
structure Matches (S : Int → StepContext) (init : Nat) (l t : Lifted) (ks : List StepProperty) (lo hi : Int) : Prop where
  model : ∀ n, lo ≤ n → n ≤ hi → l.at n = some (S n).context.base ∧ l.typed n
  table : ∀ n, lo ≤ n → n ≤ hi → t.at n = some (S n).table
  free : ∀ n, (S n).context.constraints = []
  properties : ∀ n, (S n).properties = ks
  starts : l.init = init ∧ t.init = init

/-- One invariant over pairs, checked once, gives the states and the steps of each number. -/
theorem safe_for {S : Int → StepContext} {init l t ks lo hi} (same : Matches S init l t ks lo hi)
    (shaped : (l.shaped && (t.shaped && t.judges ks)) = true) {h : Hint} {frames pieces c}
    (starts : startChecks l h hi frames lo pieces = true) (body : stepCheck l.wrapped h c = true)
    {h' : Hint} {frames' pieces'} (table : startChecks t h' hi frames' lo pieces' = true)
    (linked : h.steps = t.judging.prog) {e} (edges : edgeCheck l.wrapped h (t.overPairs ks) e = true) :
    ∀ n, lo ≤ n → n ≤ hi → SafeFor S init n := by
  intro n low high
  simp only [Bool.and_eq_true] at shaped
  obtain ⟨shaped, shaped', judges⟩ := shaped
  obtain ⟨d, ty⟩ := same.model n low high
  have d' := same.table n low high
  obtain ⟨_, _, _, _, _, a, b, piece⟩ := starts_cover high low starts
  obtain ⟨v, vs, ran, safe, inside⟩ := inside_at shaped piece body a b d ty
  obtain ⟨_, _, _, _, _, a', b', piece'⟩ := starts_cover high low table
  obtain ⟨w, ws, ran', _⟩ := begins_at shaped' piece' a' b' d'
  have is : (started (S n) (compact (v :: vs)) (compact (w :: ws))).context =
      ⟨{ (S n).context.base with starts := compact (v :: vs) }, []⟩ := by
    simp only [started, same.free n]
  refine ⟨v, vs, w, ws, same.starts.1 ▸ ran, same.starts.2 ▸ ran', by rw [is]; exact safe, ?_⟩
  refine StepContext.holds_within (fun u => h.Inv (tables l.wrapped.base.prog h) (pair n u)) (by rw [is]; exact inside) ?_
  intro u inv x m
  have m : x ∈ (S n).context.base.edges u := m
  obtain ⟨_, look, _⟩ := step_sound body (v := pair n u) rfl inv
  obtain ⟨us, look', rfl⟩ := look_drops d shaped ty look
  simp only [Program.edges, look', mem_dedup] at m
  have m' : pair n x ∈ l.wrapped.base.edges (pair n u) := by
    simp only [Program.edges, look, mem_dedup]
    exact List.mem_map_of_mem m
  have good := edge_sound (s := l.edges t ks) linked edges (v := pair n u) rfl inv _ m'
  have ks_ := same.properties n
  exact StepContext.judge_starts.trans <| judge_pair (s := S n) (l := l) d' (by rw [ks_]; exact judges) (by rw [ks_]; exact good)

end F0.V11.Number
