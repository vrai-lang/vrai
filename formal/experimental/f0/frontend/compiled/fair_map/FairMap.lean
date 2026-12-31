import FairRefineStatementV11
import V11FairRefineCert
import Refinement

/-!
One unfiltered fair request and every temporal property, on one closed
finite state tree. The graph supplies executable code, including the map.
Only decoded evidence enters here. No search or parser is imported.
-/
namespace F0.V11.Compiled.FairMap
open Surface (Graph)
open FairRefineStatementV11 (Claim Fairs Outcome describes pendingOf claim)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

structure Evidence where
  binding : RefinementBinding
  source : List Instance
  target : List Instance
  states : Tree
  fair : FairProof
  properties : List (Occurrence × Proof)

inductive Reason where
  | reader | noFairRequest | multiple | unsupported | vacant | binding
  | source | target | properties | filters | steps | scope | pending
  | limit | noStart | starts | closure | mappedStart | mappedStep
  | clauses | fairProof | product
  deriving Repr, DecidableEq

def keys (e : Evidence) := e.properties.map Prod.fst
def listings (e : Evidence) : Fairs := ⟨[(e.binding.slot, .selected e.target)], e.source, []⟩
def outcome (e : Evidence) : Outcome := .holds (keys e) [e.binding.slot]

-- The same RefineContext supplies the program to both checkers. In the
-- absence of properties the temporal reader does not expand fairness.
def temporal (c : FairContext) (f : Fairness) (a : List Answer) : TemporalContext :=
  ⟨c.base, f, a.map (·.brief), a.filterMap (·.judged)⟩

def binding (g : Graph) (m : String) : Except Reason RefinementBinding := do
  let .ok (_, rs) := rows g m | throw .reader
  unless rs.any (fun r => r.fair.isSome) do
    if rs.any (fun r => match r.owed with | .vacant _ => true | _ => false) then throw .vacant
    if rs.any (fun r => match r.owed with | .plain _ => false | _ => true) then throw .unsupported
    throw .noFairRequest
  let [r] := rs | throw .multiple
  return bindingFor r.request

-- Limit the exponential property product before enumerating valuations.
-- Framing and the outer deadline remain the caller's responsibility.
def shape (c : FairContext) (t : TemporalContext) : Option Reason :=
  if !c.base.steps.context.constraints.isEmpty then some .filters
  else if c.base.steps.setting.isSome || !c.base.steps.properties.isEmpty then some .steps
  else if c.program.starts.isEmpty then some .noStart
  else if !c.model.vacant.isEmpty then some .vacant
  else if c.model.instances.length > 32 || t.standings.length > 32 ||
      t.judged.any (fun j => (j.form.plain.bodies.take 9).length > 8) then some .limit
  else if t.standings.map Prod.fst ≠ t.judged.map (·.at_) then some .unsupported
  else match c.judged with
    | [f] =>
      if f.goals.instances.isEmpty || !f.goals.vacant.isEmpty then some .vacant
      else if f.goals.instances.length > 32 then some .limit else none
    | _ => some .noFairRequest

def labels (c : FairContext) (t : TemporalContext)
    (e : Evidence) : Option Reason := Id.run do
  if let some why := shape c t then return some why
  let [f] := c.judged | return some .noFairRequest
  if e.source ≠ c.model.instances then return some .source
  if e.target ≠ f.goals.instances then return some .target
  if e.fair.graphs.length ≠ e.target.length then return some .clauses
  if keys e ≠ t.standings.map Prod.fst then return some .properties
  if (limitsR c.program ⟨4096, 100000⟩ (.holds e.states)).isSome then return some .limit
  return none

def replay (g : Graph) (m : String) (c : FairContext) (t : TemporalContext)
    (e : Evidence) : Except Reason Unit :=
  match labels c t e with
  | some why => .error why
  | none =>
    if describes g m .Full [] none [(e.binding.slot, .fair)] (listings e) t.standings
        c.program.scope (outcome e) = false then .error .scope
    else if (pendingOf g m (outcome e)).isEmpty = false then .error .pending
    else if c.base.steps.context.constraints.isEmpty = false then .error .filters
    else if c.base.steps.properties.isEmpty = false then .error .steps
    else if c.program.starts.all e.states.has = false then .error .starts
    else if clean c.program e.states e.states = false then .error .closure
    else if opensAll c.whole = false then .error .mappedStart
    else if e.states.every (goodR c.whole e.states) = false then .error .mappedStep
    else if provesF c e.binding.slot e.states e.fair = false then .error .fairProof
    else if e.properties.all (fun p => proves t p.1 e.states p.2) = false then .error .product
    else .ok ()

/-- The result always names the exact binding, clause instances and property
positions through its evidence index. Only a full claim can inhabit it. -/
structure Result (g : Graph) (m : String) (e : Evidence) where private mk ::
  private linked : binding g m = .ok e.binding
  private questions : List (Occurrence × AskedT)
  private certified : Claim g m .Full [] none [(e.binding.slot, .fair)] (listings e) []
    questions (outcome e)

def asked {g m e} (r : Result g m e) := r.questions

theorem replay_sound {g m e} {c : FairContext} {f a} (bound : BoundF g m c.program.scope c)
    (read : answers g m = .ok (f, a)) (ok : replay g m c (temporal c f a) e = .ok ()) :
    Claim g m .Full [] none [(e.binding.slot, .fair)] (listings e) []
      (temporal c f a).standings (outcome e) := by
  unfold replay at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i desc
  split at ok <;> try contradiction
  rename_i pending
  split at ok <;> try contradiction
  rename_i free
  split at ok <;> try contradiction
  rename_i steps
  split at ok <;> try contradiction
  rename_i starts
  split at ok <;> try contradiction
  rename_i body
  split at ok <;> try contradiction
  rename_i first
  split at ok <;> try contradiction
  rename_i edges
  split at ok <;> try contradiction
  rename_i fair
  split at ok <;> try contradiction
  rename_i products
  simp only [Bool.not_eq_false] at desc pending free steps starts body first edges fair products
  have full := closedF (all := e.states) (k := e.binding.slot) (p := e.fair) bound ⟨List.isEmpty_iff.mp free, List.isEmpty_iff.mp steps⟩ starts body first edges fair
  have bt : BoundT g m c.program.scope (temporal c f a) :=
    ⟨readT_of (readF_parts bound.1).1 read, rfl⟩
  have safe : SafeT g m c.program.scope (keys e) := by
    refine safeT_of_safeR bt (safeR_of_safeF full) ?_
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    exact proves_sound (c := temporal c f a) (all := e.states) (p := p.2) (k := p.1)
      (reached_mem starts body) (List.all_eq_true.mp products p hp)
  have result := claim desc ⟨safe, full⟩
  rw [List.isEmpty_iff.mp pending] at result
  exact result

def check (g : Graph) (m : String) (e : Evidence) : Except Reason (Result g m e) :=
  match hb : binding g m with
  | .error why => .error why
  | .ok b =>
    if he : b = e.binding then
      match hf : readF g m with
      | .error _ => .error .reader
      | .ok c =>
        match ht : answers g m with
        | .error _ => .error .reader
        | .ok (f, a) =>
          match h : replay g m c (temporal c f a) e with
          | .error why => .error why
          | .ok () => .ok ⟨hb.trans (congrArg Except.ok he), (temporal c f a).standings,
              replay_sound ⟨hf, rfl⟩ ht h⟩
    else .error .binding

theorem check_sound {g m e r} (_ok : check g m e = .ok r) :
    binding g m = .ok e.binding ∧
    Claim g m .Full [] none [(e.binding.slot, .fair)] (listings e) []
      (asked r) (outcome e) := ⟨r.linked, r.certified⟩

end F0.V11.Compiled.FairMap
