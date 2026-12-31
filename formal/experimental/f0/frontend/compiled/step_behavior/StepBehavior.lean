import BehaviorStatementV11
import V11BehaviorCert

/-!
Positive answers for all state, step and temporal duties in a single Behavior reading.
Only decoded proposals enter here. Search and export belong to the controls.
-/

namespace F0.V11.Compiled.StepBehavior
open Surface (Graph)

structure Evidence where
  states : Tree
  steps : Option Listing
  fairness : List Instance
  views : List Occurrence
  products : List (Occurrence × Products)

structure Result where
  steps : Option Listing
  lists : BehaviorStatementV11.Lists
  keys : List Occurrence

inductive Reason where
  | reader | constraints | requests | noStarts | emptySteps | noProperties
  | vacant | emptyFairness | openProperty | stepSlots | fairness | omitted
  | starts | closure | edge | refinement | missing | order | extra | continuation | product
  deriving Repr, DecidableEq

/-- Positions come from the reader, including occurrences of identical formulas. -/
def duties (c : BehaviorContext) : Result :=
  ⟨c.refined.steps.setting,
   ⟨c.asks, c.owes, c.model.expansion.instances, c.model.expansion.vacant, c.model.views⟩,
   c.judged.map (·.at_)⟩

def emptyFairness (c : BehaviorContext) : Bool :=
  match c.program.scope with
  | .full => false
  | .projected excluded _ =>
    excluded.any (·.1 == "fairness") && c.model.expansion.written.isEmpty

/-- The proposal can veto a reading but cannot supply a name, action or formula to run. -/
def slots (c : BehaviorContext) (e : Evidence) : Option Reason :=
  let r := duties c
  if c.program.starts.isEmpty then some .noStarts
  else if !c.owes.isEmpty then some .requests
  else if r.steps.any (·.names.isEmpty) then some .emptySteps
  else if c.asks.isEmpty then some .noProperties
  else if !r.lists.vacant.isEmpty then some .vacant
  else if !c.asks.all (·.2.judged) || decide (r.keys ≠ c.asks.map (·.1)) then some .openProperty
  else if emptyFairness c then some .emptyFairness
  else if e.steps ≠ r.steps then some .stepSlots
  else if e.fairness ≠ r.lists.model ∨ e.views ≠ r.lists.views then some .fairness
  else none

/-- Classify a failed product. In particular a closed tree, even with no outgoing
edges at some states, cannot replace the fair ways required by provesB. -/
def productError (c : TemporalContext) (t : Tree) : Products → Reason
  | .parts [] => .product
  | .whole p | .parts (p :: _) => if closes c t p.ways then .product else .continuation

def replay (c : TemporalContext) (t : Tree) :
    List Occurrence → List (Occurrence × Products) → Option Reason
  | [], [] => none
  | [], _ :: _ => some .extra
  | _ :: _, [] => some .missing
  | k :: ks, (l, p) :: ps =>
    if k = l then
      if provesB c k t p then replay c t ks ps else some (productError c t p)
    else some .order

theorem replay_sound {g m} {c : BehaviorContext} {t : Tree} {ks ps} (bound : BoundB g m c.program.scope c)
    (base : SafeB g m c.program.scope [] [])
    (starts : c.program.starts.all t.has = true) (body : Clean c.program t t)
    (ok : replay c.temporal t ks ps = none) : SafeB g m c.program.scope ks [] := by
  induction ks generalizing ps with
  | nil => exact base
  | cons k ks ih =>
    rcases ps with _ | ⟨⟨l, p⟩, ps⟩
    · contradiction
    simp only [replay] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    exact propertyB bound (ih ok) starts body (by assumption)

/-- The step check ranges over raw successors, even those already in the tree.
The empty case uses the same state proof. -/
theorem steps_sound {g m} {c : BehaviorContext} {t : Tree} (bound : BoundB g m c.program.scope c)
    (free : c.refined.steps.context.constraints = [])
    (starts : c.program.starts.all t.has = true) (body : Clean c.program t t)
    (edges : (c.refined.steps.properties.isEmpty || t.every c.refined.steps.heldAt) = true) :
    SafeS g m c.program.scope := by
  have bs := boundS_of_boundR (boundR_of_boundB bound)
  have state : c.refined.steps.context.Safe := by
    unfold Context.Safe
    rw [free]
    exact closed_safe starts body
  rcases (Bool.or_eq_true _ _).mp edges with nil | held
  · exact ⟨_, bs, (StepContext.safe_nil (List.isEmpty_iff.mp nil)).mpr state⟩
  · exact safeS bs ⟨_, boundC_of_boundS bs, state⟩ (inside starts body) held

def checkRead (g : Graph) (m : String) (c : BehaviorContext) (e : Evidence) : Except Reason Result :=
  let t := e.states
  let r := duties c
  let out := BehaviorStatementV11.Outcome.holds r.keys []
  if c.refined.steps.context.constraints.isEmpty = false then .error .constraints else
  match slots c e with
  | some why => .error why
  | none =>
    if BehaviorStatementV11.describes g m .Full [] r.steps [] r.lists c.program.scope out = false then
      .error .omitted
    else if (BehaviorStatementV11.pendingOf g m out).isEmpty = false then .error .requests
    else if c.program.starts.all t.has = false then .error .starts
    else if clean c.program t t = false then .error .closure
    else if (c.refined.steps.properties.isEmpty || t.every c.refined.steps.heldAt) = false then .error .edge
    else if (opensAll c.fair.whole && t.every (goodR c.fair.whole t)) = false then .error .refinement
    else match replay c.temporal t r.keys e.products with
      | none => .ok r
      | some why => .error why

def check (g : Graph) (m : String) (e : Evidence) : Except Reason Result :=
  match readB g m with
  | .error _ => .error .reader
  | .ok c => checkRead g m c e

theorem check_sound {g m e r} (ok : check g m e = .ok r) :
    BehaviorStatementV11.Claim g m .Full [] r.steps [] r.lists [] (.holds r.keys []) := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i c read
  have b : BoundB g m c.program.scope c := ⟨read, rfl⟩
  unfold checkRead at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i free
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i desc
  split at ok <;> try contradiction
  rename_i pending
  split at ok <;> try contradiction
  rename_i starts
  split at ok <;> try contradiction
  rename_i body
  split at ok <;> try contradiction
  rename_i edges
  split at ok <;> try contradiction
  rename_i requests
  split at ok <;> try contradiction
  rename_i products
  cases ok
  simp only [Bool.not_eq_false] at free desc pending starts body edges requests
  have ss := steps_sound b (List.isEmpty_iff.mp free) starts body edges
  obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp requests
  have base := (baseB b ss (inside starts body) first rest).1
  have result := BehaviorStatementV11.claim desc (replay_sound b base starts body products)
  rw [List.isEmpty_iff.mp pending] at result
  exact result

end F0.V11.Compiled.StepBehavior
