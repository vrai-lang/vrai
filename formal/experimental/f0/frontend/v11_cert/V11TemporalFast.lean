import V11RefineFast
import V11TemporalQuote
import V11TemporalSplit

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
