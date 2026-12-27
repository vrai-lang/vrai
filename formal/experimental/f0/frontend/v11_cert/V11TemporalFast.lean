import V11RefineFast
import V11TemporalQuote
import V11TemporalSplit
import V11FairRefineCert

/-!
# Temporal properties beside the closures of this lane

`V11TemporalCert` shows that a property holds from a search tree that has every reachable state. Here the same
follows from a table that is checked by slot, so one closure serves the states, the steps, the refinements and
each property. The checks of `V11TemporalSplit` go along the slices of that table, by the commands below.
-/

namespace F0.V11
open F0.Canonical (Coverage)
open Surface (Graph)

/-- A table checked by slot has every reachable state. -/
theorem Fast.reached {p : Program} {all ns} (starts : Fast.hits all p.starts ns = true)
    (body : Fast.Covered p all all) : ∀ v, Reached p v → all.Mem v := by
  intro v h
  induction h with
  | start h => exact Fast.mem_hits starts _ h
  | step _ e ih =>
    obtain ⟨ws, l, k⟩ := body _ ih
    simp only [Program.edges, l, mem_dedup] at e
    exact k _ e

/-- **Safe, and one more property holds.** As `holdsT`, for any proof that `all` has every reachable state. -/
theorem holdsT_of {g : Graph} {m : String} {scope : Coverage} {c ks k all p} (bound : BoundT g m scope c)
    (older : SafeT g m scope ks) (reached : ∀ v, Reached c.base v → all.Mem v) (h : proves c k all p = true) :
    SafeT g m scope (k :: ks) := by
  obtain ⟨d, b, safe, holds⟩ := older
  cases Except.ok.inj (bound.1.symm.trans b.1)
  refine ⟨c, bound, safe, fun i mem => ?_⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact proves_sound reached h
  · exact holds i mem

/-! ## Temporal checks on a covered table

`legal.steps` evaluates the range and invariants again via `Program.look`. A slot proof
already supplies the successful look for every state of the table. Only there can
we use the raw transition instead. The loop case of `leads` still checks every
state of the loop, which need not be in the table. -/

namespace Fast

def onSteps (p : Program) (test : V → List V → Bool) (v : V) : Bool :=
  match p.transition v with
  | .done ws false => test v ws
  | _ => false

private theorem same_steps {p : Program} {v ws us}
    (look : p.look v = .ok (ws, none)) (ran : p.transition v = .done us false) : us = ws := by
  unfold Program.look at look
  rw [ran] at look
  dsimp only at look
  repeat' first | (cases look <;> rfl) | split at look

theorem each_steps {p : Program} {all t : Tree} (body : Covered p all t) (test : V → List V → Bool)
    (h : EachState (onSteps p test) t) : EachState (fun v => test v (legal.steps p v)) t := by
  induction t with
  | leaf => rfl
  | node l v r left right =>
    simp only [EachState, Tree.every, Bool.and_eq_true] at h
    refine EachState.node (left (fun w m => body w (.inl m)) h.1) ?_
      (right (fun w m => body w (.inr (.inr m))) h.2.2)
    obtain ⟨ws, look, _⟩ := body v (.inr (.inl rfl))
    simp only [legal.steps, look]
    have k := h.2.1
    unfold onSteps at k
    split at k
    · rename_i us ran
      rw [← same_steps look ran]
      exact k
    · cases k

/-! On a plain slot table, check the state predicate on the very successors
    that proved closure. Only the current state's lookup is shared. -/
namespace WithSteps

def step (p : Program) (test : V → List V → Bool) (all : Tree) (v : V) (ns : List Nat) : Bool :=
  match p.look v with
  | .ok (ws, none) => hits all ws ns && test v ws
  | _ => false

def Stepped (p : Program) (test : V → List V → Bool) (all : Tree) (v : V) : Prop :=
  Fast.Stepped p all v ∧ test v (legal.steps p v) = true

theorem step_sound {p test all v ns} (h : step p test all v ns = true) : Stepped p test all v := by
  unfold step at h
  split at h
  next ws look =>
    obtain ⟨slots, ok⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨⟨ws, look, mem_hits slots⟩, by simpa only [legal.steps, look] using ok⟩
  next => cases h

def cover (p : Program) (test : V → List V → Bool) (all : Tree) : Tree → Slots → Bool
  | .leaf, .leaf => true
  | .node l v r, .node a ns b => cover p test all l a && (step p test all v ns && cover p test all r b)
  | _, _ => false

def Covered (p : Program) (test : V → List V → Bool) (all t : Tree) : Prop :=
  Fast.Covered p all t ∧ EachState (fun v => test v (legal.steps p v)) t

theorem Covered.node {p test all l v r} (a : Covered p test all l)
    (b : Stepped p test all v) (d : Covered p test all r) : Covered p test all (.node l v r) :=
  ⟨Fast.Covered.node a.1 b.1 d.1, EachState.node a.2 b.2 d.2⟩

theorem covered {p test all} : ∀ {t s}, cover p test all t s = true → Covered p test all t
  | .leaf, _, _ => ⟨fun _ m => False.elim m, rfl⟩
  | .node .., .leaf, h => by cases h
  | .node l v r, .node a ns b, h => by
    simp only [cover, Bool.and_eq_true] at h
    exact Covered.node (covered h.1) (step_sound h.2.1) (covered h.2.2)

open Lean Elab Command in
elab "sliceWith " test:ident path:str at_:str : command => do
  let predicate ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo test
  let k := { states with
    space := `F0.V11.Fast.WithSteps
    claim := ``Stepped
    check := ``step
    sound := ``step_sound
    context := [mkConst `program, mkConst predicate] }
  k.slice path.getString at_.getString

end WithSteps

namespace Continuation

/-- A path may finish with a long loop. Keep its fairness and endpoint
    checks at the source, and prove its transitions in separate reductions. -/
def rest (c : TemporalContext) (paths : Map Way) (v : V) (ws : List V) : Bool :=
  c.fairness.answered v && match paths.find v with
  | some (.loop l) => l.stem.isEmpty && l.head.same v && c.fairness.clauses.all (c.fairness.kept l)
  | _ => c.goesOnWith paths v ws

def edges (paths : Map Way) (v : V) : List (V × V) :=
  match paths.find v with
  | some (.loop l) => l.steps.states
  | _ => []

def collect (paths : Map Way) : Tree → List (V × V)
  | .leaf => []
  | .node l v r => collect paths l ++ edges paths v ++ collect paths r

theorem both {xs : List (V × V)} {test : V × V → Bool} (n : Nat)
    (l : (xs.take n).all test = true) (r : (xs.drop n).all test = true) : xs.all test = true := by
  rw [← List.take_append_drop n xs, List.all_append, l, r]
  rfl

theorem single {c : TemporalContext} {paths all v}
    (base : WithSteps.Stepped c.base (rest c paths) all v)
    (ok : (edges paths v).all (fun e => c.base.goes e.1 e.2) = true) :
    WithSteps.Stepped c.base (fun u ws => c.fairness.answered u && c.goesOnWith paths u ws) all v := by
  refine ⟨base.1, ?_⟩
  cases h : paths.find v with
  | none => simpa only [rest, h] using base.2
  | some y =>
    cases y with
    | step => simpa only [rest, h] using base.2
    | loop l =>
      simp only [edges, h] at ok
      simpa only [rest, TemporalContext.goesOnWith, h, leads, TemporalContext.fairly,
        ok, Bool.true_and] using base.2

theorem complete {c : TemporalContext} {paths all t}
    (base : WithSteps.Covered c.base (rest c paths) all t)
    (ok : (collect paths t).all (fun e => c.base.goes e.1 e.2) = true) :
    WithSteps.Covered c.base (fun u ws => c.fairness.answered u && c.goesOnWith paths u ws) all t := by
  induction t with
  | leaf => exact ⟨base.1, rfl⟩
  | node l v r left right =>
    obtain ⟨closed, each⟩ := base
    simp only [EachState, Tree.every, Bool.and_eq_true] at each
    simp only [collect, List.all_append, Bool.and_eq_true] at ok
    exact WithSteps.Covered.node
      (left ⟨fun _ m => closed _ (.inl m), each.1⟩ ok.1.1)
      (single (c := c) (paths := paths) ⟨closed v (.inr (.inl rfl)), each.2.1⟩ ok.1.2)
      (right ⟨fun _ m => closed _ (.inr (.inr m)), each.2.2⟩ ok.2)

end Continuation

theorem judged {c : TemporalContext} {k j all ways ns p} (suffix : Bool) (at_ : c.at_ k = some j)
    (reached : ∀ v, Reached c.base v → all.Mem v) (body : Covered c.base all all)
    (on : EachState (onSteps c.base (c.goesOnWith ways)) all)
    (each : EachState (onSteps c.base (c.passesWith j ns p suffix)) all)
    (first : c.startsFor j ns suffix = true) : ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j :=
  judged_each suffix at_ reached (each_steps body (c.goesOnWith ways) on)
    (each_steps body (c.passesWith j ns p suffix) each) first

end Fast

/-! ## Slices

The commands only write terms, and the kernel checks each of them. -/

open Lean Elab Command

/-- What the checks of `V11TemporalSplit` read of a certificate: a `Proof` without its list of arcs. -/
structure EachProof where
  ways : Map Way
  nodes : Nodes
  empty : Empty
  suffix : Bool

def EachProof.ofJson (j : Json) : Except String EachProof := do
  pure { ways := ← Map.ofJson Way.ofJson (← j.getObjVal? "ways")
         nodes := ← Map.ofJson fromJson? (← j.getObjVal? "nodes")
         empty := ← Empty.ofJson (← j.getObjVal? "empty")
         suffix := ← match j.getObjVal? "suffix" with | .ok b => b.getBool? | .error _ => pure false }

/-- A definition without compiled code, which a long literal has no use for. -/
private def literal (name : String) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl { name := .mkSimple name, levelParams := [], type, value, hints := .abbrev,
                                      safety := .safe }

/-- A predicate over the same literals. Like its tables it is only used by the kernel. -/
elab "statecheck " name:ident " := " value:term : command => do
  let type := Lean.mkForall .anonymous .default (mkConst ``V) (mkConst ``Bool)
  let term ← liftTermElabM do
    let e ← Term.elabTermEnsuringType value type
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  literal name.getId.toString type term

/-- `waytable "temporal.json" "4.0"` defines `ways_`, from what the file has for that property. -/
elab "waytable " path:str key:str : command => do
  let p ← entry path.getString key.getString "proof" EachProof.ofJson
  literal "ways_" (mkApp (mkConst ``Map) (mkConst ``Way)) (toExpr p.ways)

/-- `nodetable 0 "temporal.json" "4.0"` defines `nodes0_`, `empty0_` and `suffix0_`. -/
elab "nodetable " i:num path:str key:str : command => do
  let p ← entry path.getString key.getString "proof" EachProof.ofJson
  literal s!"nodes{i.getNat}_" (mkConst ``Nodes) (toExpr p.nodes)
  literal s!"empty{i.getNat}_" (mkConst ``Empty) (toExpr p.empty)
  literal s!"suffix{i.getNat}_" (mkConst ``Bool) (toExpr p.suffix)

/-- `eachslice w x good "01"` proves `w_01 : EachState good t_01`, and `x_` for the state that separates this slice
from the next. -/
elab "eachslice " h:ident r:ident good:ident path:str : command => do
  let good := mkConst (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo good)
  Fast.everySlice h.getId.toString r.getId.toString path.getString (mkApp2 (mkConst ``EachState) good) good
    fun parts => mkAppN (mkConst ``EachState.node) (#[good] ++ parts)

end F0.V11
