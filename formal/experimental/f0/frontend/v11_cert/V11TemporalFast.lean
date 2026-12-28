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

/-- Split a product's initial-state checks without dropping the middle
state of an odd list. Each side can reduce in a separate declaration. -/
theorem starts_halves {vs : List V} {test : V → Bool}
    (left : (vs.take (vs.length / 2)).all test = true)
    (right : (vs.drop (vs.length / 2)).all test = true) : vs.all test = true := by
  have both : (vs.take (vs.length / 2) ++ vs.drop (vs.length / 2)).all test = true := by
    rw [List.all_append, left, right]
    rfl
  rwa [List.take_append_drop] at both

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

/-- Checking viability at the target can run its actions again for each
    incoming edge. Try the arc first. If it is missing or fails, we still
    have to show that the target guess is impossible. -/
private def onward (x : Product) (p : Empty) (v w : V)
    (there : List (List Bool × Nat)) (bs : List Bool) (i : Nat) : Bool :=
  (vectors x.bodies.length).all fun cs =>
    !carries (x.values · v) x.bodies bs cs ||
    (match numberOf cs there with
     | some k => p.fine x.conds ⟨i, k, x.marks v bs w⟩
     | none => false) || !viable (x.values · w) x.bodies cs

private theorem onward_eq (x : Product) (p v w there bs i) :
    onward x p v w there bs i = x.onward x.context.fairness p v w there bs i := by
  have reorder (a b r : Bool) : (!a || r || !b) = (!(a && b) || r) := by
    cases a <;> cases b <;> cases r <;> rfl
  simp only [onward, Product.onward, Product.marks, reorder]
  rfl

private def tight (x : Product) (ns : Nodes) (p : Empty) (v : V) (steps : List V) : Bool :=
  match ns.find v with
  | none => true
  | some rows => (v :: steps).all fun w =>
    rows.all fun r => onward x p v w ((ns.find w).getD []) r.1 r.2

private theorem tight_eq (x : Product) (ns p v steps) :
    tight x ns p v steps = x.tight ns p v steps := by
  simp only [tight, Product.tight, Product.tightWith, onward_eq]
  rfl

def passesWith (c : TemporalContext) (j : JudgedT) (ns : Nodes) (p : Empty) (suffix : Bool)
    (v : V) (steps : List V) : Bool :=
  c.answered j v && if suffix then
    match j.form.plain with
    | .always f => (c.forFormula j f).beginsAt ns f v && tight (c.forFormula j f) ns p v steps
    | _ => false
  else tight (c.product j) ns p v steps

theorem passesWith_eq (c : TemporalContext) (j ns p suffix) :
    passesWith c j ns p suffix = c.passesWith j ns p suffix := by
  funext v steps
  simp only [passesWith, TemporalContext.passesWith, tight_eq]
  rfl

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
    (each : EachState (onSteps c.base (passesWith c j ns p suffix)) all)
    (first : c.startsFor j ns suffix = true) : ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j := by
  rw [passesWith_eq] at each
  exact judged_each suffix at_ reached (each_steps body (c.goesOnWith ways) on)
    (each_steps body (c.passesWith j ns p suffix) each) first

end Fast

/-! ## An additional state check in the same reduction as a slot proof -/

namespace Fast.Along

/-- Share the transition of one state and release it before the next state. -/
def single : Kind := { states with batch := 1 }

def step (c : RefineContext) (test : V → Bool) (all : Tree) (v : V) (ns : List Nat) : Bool :=
  Joint.step false c all v ns && test v

def Stepped (c : RefineContext) (test : V → Bool) (all : Tree) (v : V) : Prop :=
  Joint.Stepped false c all v ∧ test v = true

theorem step_sound {c test all v ns} (h : step c test all v ns = true) :
    Stepped c test all v := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨Joint.step_sound a, b⟩

def cover (c : RefineContext) (test : V → Bool) (all t : Tree) (s : Slots) : Bool :=
  Joint.cover false c all t s && t.every test

def Covered (c : RefineContext) (test : V → Bool) (all t : Tree) : Prop :=
  Joint.Covered false c all t ∧ EachState test t

theorem covered {c test all t s} (h : cover c test all t s = true) : Covered c test all t := by
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨Joint.covered a, b⟩

theorem Covered.node {c test all l v r} (a : Covered c test all l)
    (b : Stepped c test all v) (d : Covered c test all r) : Covered c test all (.node l v r) :=
  ⟨Joint.Covered.node a.1 b.1 d.1, EachState.node a.2 b.2 d.2⟩

open Lean Elab Command in
elab "alongslice " good:ident path:str at_:str : command => do
  let test := mkConst (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo good)
  let k := { single with
    space := `F0.V11.Fast.Along
    claim := ``Stepped
    check := ``step
    sound := ``step_sound
    context := [mkConst `mapped, test] }
  k.slice path.getString at_.getString

end Fast.Along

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

/-- Name subtrees down to single states so each temporal reduction can release
its product and fair-path terms before the next state. Closure proofs can
still check several states at once using the same named subtrees. -/
elab "temporalTable " path:str : command => do
  Fast.Along.single.table path.getString

/-- `eachslice w x good "01"` proves `w_01 : EachState good t_01`, and `x_` for the state that separates this slice
from the next. -/
elab "eachslice " h:ident r:ident good:ident path:str : command => do
  let good := mkConst (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo good)
  Fast.everySlice h.getId.toString r.getId.toString path.getString (mkApp2 (mkConst ``EachState) good) good
    fun parts => mkAppN (mkConst ``EachState.node) (#[good] ++ parts)

/-! The constrained closure and a response both inspect the transition
at the same state. Check them in one kernel declaration per state, then
project the two premises needed by the original proofs. -/

namespace Fast.Responding

private def target (all : Tree) (n : Nat) : Option V :=
  if Nat.beq n 0 then none else fetch all n

/-- Slot zero is justified by a rejected edge. A positive slot points at an
admitted state, and also has to pass any step constraints from this source.
Recover exactly the filtered list, preserving order and duplicates. -/
private theorem targets {c all from_} (body : FastC.Covered c all all) :
    ∀ {ws ns}, FastC.lands c all from_ ws ns = true →
    ns.filterMap (target all) = ws.filter (admitted c from_)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | w :: ws, n :: ns, h => by
    simp only [FastC.lands, Bool.and_eq_true] at h
    have k := h.1
    cases z : Nat.beq n 0 with
    | true =>
      simp only [FastC.land, z] at k
      have no := (outside_sound k).1
      simp [target, z, admitted, no, targets body h.2]
    | false =>
      obtain ⟨m, ok⟩ := FastC.land_mem k z
      have yes : admitted c from_ w = true := by
        apply admitted_iff.mpr
        rcases ok with empty | yes
        · rw [Context.lets_stepless empty, ← Context.lets_none]
          exact (body w m).1
        · exact yes
      simp only [FastC.land, z, Bool.and_eq_true] at k
      have same := k.1
      split at same
      · rename_i v found
        simp [target, z, found, yes, targets body h.2, ← same_iff.mp same]
      · cases same

def original (c : RefineContext) (test : V → List V → Bool) (v : V) : Bool :=
  let p := c.steps.context
  test v ((legal.steps p.base v).filter (admitted p (some v)))

def step (c : RefineContext) (test : V → List V → Bool) (all : Tree) (v : V) (ns : List Nat) : Bool :=
  Joint.step true c all v ns && test v (ns.filterMap (target all))

def Stepped (c : RefineContext) (test : V → List V → Bool) (all : Tree) (v : V) : Prop :=
  Joint.Stepped true c all v ∧ (FastC.Covered c.steps.context all all → original c test v = true)

theorem step_sound {c test all v ns} (h : step c test all v ns = true) : Stepped c test all v := by
  obtain ⟨joint, checked⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Joint.step_sound joint, fun body => ?_⟩
  simp only [Joint.step] at joint
  split at joint
  · rename_i ws look
    simp only [ite_true, Bool.and_eq_true] at joint
    rw [targets body joint.1.1.2] at checked
    simpa only [original, legal.steps, look] using checked
  · cases joint

def cover (c : RefineContext) (test : V → List V → Bool) (all t : Tree) (s : Slots) : Bool :=
  Joint.cover true c all t s && t.every (original c test)

def Covered (c : RefineContext) (test : V → List V → Bool) (all t : Tree) : Prop :=
  Joint.Covered true c all t ∧ (FastC.Covered c.steps.context all all → EachState (original c test) t)

theorem covered {c test all t s} (h : cover c test all t s = true) : Covered c test all t :=
  let k := Bool.and_eq_true_iff.mp h
  ⟨Joint.covered k.1, fun _ => k.2⟩

theorem Covered.node {c test all l v r} (a : Covered c test all l)
    (b : Stepped c test all v) (d : Covered c test all r) : Covered c test all (.node l v r) :=
  ⟨Joint.Covered.node a.1 b.1 d.1, fun body => EachState.node (a.2 body) (b.2 body) (d.2 body)⟩

open Lean Elab Command in
elab "responseSlice " test:ident path:str at_:str : command => do
  let predicate ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo test
  let k := { perState with
    space := `F0.V11.Fast.Responding
    claim := ``Stepped
    check := ``step
    sound := ``step_sound
    context := [mkConst `mapped, mkConst predicate] }
  k.slice path.getString at_.getString

end Fast.Responding

end F0.V11
