import ConfinedStatementV11
import RecurrenceEvidence
import Refinement

/-!
Positive answers within the ordered state and step filters. Reuse the
existing confined and conditional-recurrence claims without changing
their meanings. The evidence supplies no programs, predicates or marks
that can override the original graph.
-/
namespace F0.V11.Compiled.FilteredHolds
open Surface (Graph)
open RecurrenceStatementV11 (Premise)
open ConfinedStatementV11 (describes)

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

abbrev Label := SourceDraft.Setting × String
abbrev Products := List (Occurrence × List Dead)

structure Evidence where
  filters : List Label
  fairness : List Instance
  states : Tree
  ways : Map Way
  properties : Products

inductive Reason where
  | reader | plain | filters | unsupported | otherDuties | noProperties
  | fairness | positions | limit | start | closure | scope | continuation
  | condition | product
  deriving DecidableEq, Repr

inductive Decision where
  | temporal
  | conditional (k : Occurrence) (premise : Premise)
  deriving DecidableEq

def keys (e : Evidence) := e.properties.map Prod.fst
def slots (e : Evidence) := e.filters.map Prod.fst

def shape (c : ConfinedContext) : Option Reason :=
  if c.context.constraints.isEmpty then some .plain
  else if c.standings.isEmpty then some .noProperties
  else if c.refined.steps.setting.isSome || !c.refined.steps.properties.isEmpty ||
      !c.refined.refined.isEmpty || !c.refined.standings.isEmpty then some .otherDuties
  else if !c.model.views.isEmpty || !c.model.expansion.vacant.isEmpty then some .unsupported
  else if c.model.expansion.instances.length > 32 || c.standings.length > 32 ||
      (c.judged.flatMap (·.duties)).length > 64 then some .limit
  else if c.judged.isEmpty then
    match c.standings with
    | [(_, .unsupported _)] => none
    | _ => some .unsupported
  else if c.standings.map Prod.fst ≠ c.judged.map (·.at_) then some .unsupported
  else if c.judged.any (fun j => j.duties.any fun
    | .live p => (p.plain.bodies.take 5).length > 4
    | _ => false) then some .limit
  else none

-- Charge both choices of each temporal guess on both ends of every raw
-- edge before expanding a product. The outer caller still bounds source
-- reading, individual evaluations, wall time and decoded input size.
def fits (c : ConfinedContext) (t : Tree) : Bool := Id.run do
  let .ok left := coverBudgetR c.base 128 ⟨8192, 131072⟩ t | return false
  let edges := t.count + (131072 - left.steps)
  let mut cost := 0
  for j in c.judged do
    for d in j.duties do
      if let .live p := d then
        cost := cost + edges * 4 ^ p.plain.bodies.length
  return decide (cost ≤ 16777216)

-- Bound branch depth as well as the number of entries, before flattening
-- a decoded tree. Every entry is charged even when a subtree is shared.
def spendMap {α} (cost : V → α → Nat) : Nat → Nat → Map α → Option Nat
  | _, n, .leaf => some n
  | 0, _, .node .. => none
  | depth+1, n, .node l v a r => do
    let k := 1 + cost v a
    guard (k ≤ n)
    let rest ← spendMap cost depth (n - k) l
    spendMap cost depth rest r

def spendSplit : Nat → Nat → Empty → Option Nat
  | 0, _, _ | _, 0, _ => none
  | _+1, n+1, .done | _+1, n+1, .often _ => some n
  | depth+1, n+1, .strong _ _ p => spendSplit depth n p
  | depth+1, n+1, .split _ l r => do
    let left ← spendSplit depth n l
    spendSplit depth left r

def small (e : Evidence) : Option Nat := do
  let mut left ← spendMap (fun _ w => match w with
    | Way.loop l => (l.tail.take 65537).length
    | .step .. => 0) 128 65536 e.ways
  left := left + 1048576
  for (_, ps) in e.properties do
    guard (ps.length ≤ 64)
    for p in ps do
      guard (!p.grouped && p.arcs.length ≤ left)
      left ← spendSplit 128 (left - p.arcs.length) p.empty
      left ← spendMap (fun _ rows => rows.length) 128 left p.nodes
      -- Charge at most one table per concrete state. A repeated key
      -- could otherwise multiply the fanout of the most expensive row.
      let mut last : Option V := none
      for (v, rows) in p.nodes.toList do
        guard (e.states.has v && rows.length ≤ 16)
        if let some prev := last then guard (V.cmp prev v == .lt)
        last := some v
  return left

def asked (g : Graph) (m : String) : List (Occurrence × AskedT) :=
  match answers g m with
  | .ok (_, xs) => xs.map (·.brief)
  | .error _ => []

-- In the conditional case the existing claim itself enforces an empty
-- omission list, exactly this singleton listing and no pending request.
def established (g : Graph) (m : String) (c : ConfinedContext) (e : Evidence) : Decision → Prop
  | .temporal => ConfinedStatementV11.Claim g m .Full (slots e) none [] []
      (asked g m) c.standings (.holds (keys e))
  | .conditional k p => keys e = [k] ∧
      RecurrenceStatementV11.Claim g m k ([], slots e, [k]) p

def Sound (g : Graph) (m : String) (e : Evidence) (d : Decision) : Prop :=
  e.filters ≠ [] ∧
  (∃ plan fs, prepare g m = .ok (plan, fs) ∧ e.filters = fs.map (fun f => (f.setting, f.name))) ∧
  ∃ c, readQ g m = .ok c ∧ e.fairness = c.model.expansion.instances ∧
    keys e = c.standings.map Prod.fst ∧ established g m c e d

structure Result (g : Graph) (m : String) (e : Evidence) where private mk ::
  private answer : Decision
  private certified : Sound g m e answer

def decision {g m e} (r : Result g m e) := r.answer

def replay (c : ConfinedContext) (e : Evidence) (p : Occurrence × List Dead) : Bool :=
  provesQ c p.1 e.states ⟨e.ways, p.2⟩

theorem all_sound {g m} {c : ConfinedContext} {e : Evidence} (bound : BoundQ g m c.base.scope c)
    (free : c.refined.steps.properties = [] ∧ c.refined.refined = [])
    (starts : startsC c.context e.states = true) (body : CleanC c.context e.states e.states)
    (ok : e.properties.all (replay c e) = true) : SafeQ g m c.base.scope (keys e) := by
  refine safeQ_of_safeR bound ?_ ?_
  · refine safeR_of_safeS (boundR_of_boundQ bound)
      ⟨_, boundS_of_boundR (boundR_of_boundQ bound), ?_⟩ (by simp [free.2])
    exact (StepContext.safe_nil free.1).mpr (closedC starts body)
  · intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    exact provesQ_sound (k := p.1) (p := ⟨e.ways, p.2⟩) (insideC starts body)
      (List.all_eq_true.mp ok p hp)

-- Exclusion is a separate proof over *every* state, including goals.
-- Failure to prove it makes no assertion about feasibility.
def conditional (g : Graph) (m : String) (c : ConfinedContext) (e : Evidence)
    (bound : BoundQ g m c.base.scope c)
    (free : c.refined.steps.properties = [] ∧ c.refined.refined = [])
    (starts : startsC c.context e.states = true) (body : CleanC c.context e.states e.states)
    (begins : c.base.starts.any (admitted c.context none) = true) :
    Except Reason {d // established g m c e d} := do
  match hk : keys e with
  | [k] =>
    unless e.properties.all (·.2.isEmpty) do throw .product
    match hr : Recurrence.readRule g m c k with
    | none => throw .unsupported
    | some r =>
      if hd : RecurrenceStatementV11.describe g m k = some ([], slots e, [k]) then
        if hw : closesQ c e.states e.ways = true then
          if rows : e.states.every (Recurrence.row c r) = true then
            have proof := Recurrence.checked (ways := e.ways) bound hr free starts body begins rows hw
            if no : e.states.every (RecurrenceStatementV11.excludes c r) = true then
              return ⟨.conditional k .impossible, hk, RecurrenceStatementV11.claim
                (p := .impossible) hd bound hr proof (RecurrenceStatementV11.excluded starts body no)⟩
            else
              return ⟨.conditional k .unknown, hk,
                RecurrenceStatementV11.claim (p := .unknown) hd bound hr proof True.intro⟩
          else throw .condition
        else throw .continuation
      else throw .scope
  | _ => throw .positions

def verify (g : Graph) (m : String) (c : ConfinedContext) (e : Evidence)
    (bound : BoundQ g m c.base.scope c) : Except Reason {d // established g m c e d} := do
  if let some why := shape c then throw why
  unless fits c e.states do throw .limit
  if hf : (c.refined.steps.properties.isEmpty && c.refined.refined.isEmpty) = true then
    have free : c.refined.steps.properties = [] ∧ c.refined.refined = [] := by
      simpa only [Bool.and_eq_true, List.isEmpty_iff] using hf
    if starts : startsC c.context e.states = true then
      if begins : c.base.starts.any (admitted c.context none) = true then
        unless (small e).isSome do throw .limit
        if body : e.states.every (goodC c.context e.states) = true then
          if c.judged.isEmpty then return ← conditional g m c e bound free starts body begins
          if hd : describes g m .Full (slots e) none [] (asked g m) c.standings
              c.base.scope (.holds (keys e)) = true then
            if ok : e.properties.all (replay c e) = true then
              have h := ConfinedStatementV11.claim hd (all_sound (e := e) bound free starts body ok)
              have pending := (ConfinedStatementV11.recover_full h).2
              return ⟨.temporal, by rw [pending] at h; exact h⟩
            else throw .product
          else throw .scope
        else throw .closure
      else throw .start
    else throw .start
  else throw .otherDuties

def check (g : Graph) (m : String) (e : Evidence) : Except Reason (Result g m e) := do
  match hp : prepare g m with
  | .error _ => throw .reader
  | .ok (plan, fs) =>
    if fs.isEmpty then throw .plain
    if hn : e.filters = [] then throw .filters else
      if hf : e.filters = fs.map (fun f => (f.setting, f.name)) then
        match hr : readQ g m with
        | .error _ => throw .reader
        | .ok c =>
          if ha : e.fairness = c.model.expansion.instances then
            if hk : keys e = c.standings.map Prod.fst then
              let d ← verify g m c e ⟨hr, rfl⟩
              return ⟨d.val, hn, ⟨plan, fs, hp, hf⟩, c, hr, ha, hk, d.property⟩
            else throw .positions
          else throw .fairness
      else throw .filters

theorem check_sound {g m e r} (_ok : check g m e = .ok r) : Sound g m e (decision r) :=
  r.certified

end F0.V11.Compiled.FilteredHolds
