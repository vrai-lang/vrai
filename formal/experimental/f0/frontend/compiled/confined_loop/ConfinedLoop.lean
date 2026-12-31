import ConfinedStatementV11
import V11ConfinedCert

/-!
Decoded counterexamples only. A finite observation may end at an excluded
boundary. An infinite behavior must be admitted, including the return edge.
Neither kind of answer can erase the ordered filters.
-/
namespace F0.V11.Compiled.ConfinedLoop
open Surface (Graph)
open SourceDraft (Setting)

abbrev Label := Setting × String

inductive Witness where
  | loop (path : Loop V)
  | trace (lastFirst : List V)

structure Evidence where
  place : Occurrence
  filters : List Label
  /-- None asks for an unqualified verdict. Some [] still means under filters. -/
  omissions : Option (List Setting)
  witness : Witness

def outcome (e : Evidence) : ConfinedStatementV11.Outcome :=
  match e.witness with
  | .loop l => .refuted e.place l
  | .trace tr => .broken e.place tr

inductive Reason where
  | limit | reader | plain | scope | count | filters | position | start
  | stateFilter | stepFilter | filterFault | edge | closure | state
  | fairness | property | trace
  deriving DecidableEq, Repr

/-- Debit each occurrence, not just each distinct shared subtree. -/
def spendValue : Nat → Nat → V → Option Nat
  | 0, _, _ | _, 0, _ => none
  | _+1, n+1, .bool _ => some n
  | _+1, n+1, .int i => if i.natAbs < 2^128 then some n else none
  | d+1, n+1, .con k xs =>
    if k ≥ 2^64 then none else xs.foldlM (spendValue d) n
  | d+1, n+1, .list xs => xs.foldlM (spendValue d) n

def spendForm {α} : Nat → Nat → Form α → Option Nat
  | 0, _, _ | _, 0, _ => none
  | _+1, n+1, .atom _ => some n
  | d+1, n+1, .not p | d+1, n+1, .always p | d+1, n+1, .eventually p => spendForm d n p
  | d+1, n+1, .and p q | d+1, n+1, .or p q | d+1, n+1, .implies p q
  | d+1, n+1, .leadsTo p q => (spendForm d n p).bind fun r => spendForm d r q

/-- The decoded proposal has no multiplicities or unchecked return indices.
Cap depth and charge value nodes before invoking the source reader. -/
def preflight (e : Evidence) (fuel : Nat) : Option (Nat × Nat) := do
  let short := fun (xs : List V) => (xs.take 10001).length
  let count := match e.witness with
    | .loop l => short l.stem + 1 + short l.tail
    | .trace tr => short tr
  guard (count > 0 && count ≤ 10000)
  guard (e.place.index ≤ 10000 && e.place.position ≤ 10000)
  let pay : Nat → Setting → String → Option Nat := fun n s name => do
    let cost := 1 + s.1.utf8ByteSize + name.utf8ByteSize
    guard (s.2 ≤ 10000 && cost ≤ n)
    pure (n - cost)
  let n ← e.filters.foldlM (fun n f => pay n f.1 f.2) (min fuel 1000000)
  let n ← (e.omissions.getD []).foldlM (fun n s => pay n s "") n
  let states := match e.witness with | .loop l => l.states | .trace tr => tr
  let left ← states.foldlM (spendValue 128) n
  return (count, left)

/-- Reserve a whole table pass for each formula node per state, plus
the repeated checks of state, step, filter, refinement and fairness duties.
Reader and individual V11 evaluations still need the caller's deadline. -/
def reserve (c : ConfinedContext) (j : JudgedQ) (count left : Nat) : Option Nat := do
  let width := 1 + c.base.invariants.length + c.context.constraints.length +
    c.refined.steps.properties.length + c.refined.refined.length + c.fairness.clauses.length
  let starts := (c.base.starts.take 10001).length
  guard (starts ≤ 10000)
  let fixed := 4 * (starts + count * width)
  guard (fixed ≤ left)
  let room := (left - fixed) / (4 * count)
  let rest ← spendForm 128 room j.form
  return left - fixed - (room - rest) * (4 * count)

/-- Charge raw successor occurrences (including duplicates) and their value
nodes before comparisons or replay's filter cross product. The second counter
bounds the total raw fanout, including stuttering positions. -/
structure Room where
  work : Nat
  edges : Nat

def Room.debit (r : Room) (ws : List V) (perEdge : Nat) : Except Reason Room := do
  let size := (ws.take (r.edges + 1)).length
  let cost := size * perEdge
  if size > r.edges || cost > r.work then throw .limit
  let some n := ws.foldlM (spendValue 128) (r.work - cost) | throw .limit
  return ⟨n, r.edges - size⟩

def requireFilter (c : Context) (v : Option V) (w : V) : Except Reason Unit := do
  match c.lets v w with
  | .ok true => pure ()
  | .ok false =>
    if v.isSome && admitted c none w then throw .stepFilter else throw .stateFilter
  | _ => throw .filterFault

inductive EdgeKind where
  | next | closing | prefixStep | terminal
  deriving DecidableEq

/-- Traverse in execution order. Never execute a model action on an
unverified proposal state. Only infinite behavior gets implicit stuttering,
and only the terminal observation of a finite trace can be excluded. -/
def inspectEdge (c : Context) (room : Room) (v w : V) (kind : EdgeKind) :
    Except Reason Room := do
  let .ok (raw, none) := c.base.look v | throw .state
  let r ← room.debit raw (1 + c.constraints.length)
  if (kind == .next || kind == .closing) && w.same v then return r
  unless mem w raw do throw (if kind == .closing then .closure else .edge)
  unless kind == .terminal do requireFilter c (some v) w
  return r

def inspectTrace (c : Context) (tr : List V) (room : Room) : Except Reason Unit := do
  let first :: rest := tr.reverse | throw .trace
  unless mem first c.base.starts do throw .start
  if rest.isEmpty then return ()
  requireFilter c none first
  let total := rest.length
  let _ ← rest.zipIdx.foldlM (fun (v, r) (w, i) => do
    let next ← inspectEdge c r v w (if i + 1 == total then .terminal else .prefixStep)
    pure (w, next)) (first, room)
  return ()

def inspectLoop (c : ConfinedContext) (l : Loop V) (room : Room) : Except Reason Unit := do
  let start := l.run 0
  unless mem start c.base.starts do throw .start
  requireFilter c.context none start
  let edges := l.steps.states
  let total := edges.length
  let left ← edges.zipIdx.foldlM (fun r (edge, i) =>
    inspectEdge c.context r edge.1 edge.2 (if i + 1 == total then .closing else .next)) room
  let _ ← l.states.foldlM (fun r v => c.fairness.clauses.foldlM (fun r k => do
    let .ok ws := c.fairness.changes k v | throw .state
    Room.debit r ws 4) r) left
  unless c.fairness.clauses.all (c.fairness.kept l) do throw .fairness

def replay (c : ConfinedContext) (e : Evidence) : Bool :=
  match e.witness with
  | .loop l => refutedQ c e.place l
  | .trace tr => brokenQ c e.place tr

theorem replay_sound {g m} {c : ConfinedContext} {e : Evidence} (bound : BoundQ g m c.base.scope c)
    (h : replay c e = true) : ConfinedStatementV11.Verdict g m c.base.scope (outcome e) := by
  unfold replay at h
  unfold outcome
  cases hw : e.witness with
  | loop l => rw [hw] at h; exact lassoQ bound h
  | trace tr => rw [hw] at h; exact violationQ bound h

structure Summary where
  evidence : Evidence
  omitted : List Setting
  steps : Option Listing
  requests : List (Occurrence × Standing)
  pending : List Request
  asked : List (Occurrence × AskedT)
  confined : List (Occurrence × AskedQ)

def Sound (g : Graph) (m : String) (e : Evidence) (s : Summary) : Prop :=
  s.evidence = e ∧ e.omissions = some s.omitted ∧ e.filters ≠ [] ∧
  (∃ p fs, prepare g m = .ok (p, fs) ∧ e.filters = fs.map (fun f => (f.setting, f.name))) ∧
  ConfinedStatementV11.Claim g m (StepStatementV11.scopeOf s.omitted) (e.filters.map Prod.fst)
    s.steps s.requests s.pending s.asked s.confined (outcome e)

/-- The public view is not a record field. The erased proof also binds the
entire payload to its exact graph, model and evidence. -/
structure Result (g : Graph) (m : String) (e : Evidence) where private mk ::
  private payload : Summary
  private certified : Sound g m e payload

def view {g m e} (r : Result g m e) : Summary := r.payload

def check (g : Graph) (m : String) (e : Evidence) (fuel := 1000000) :
    Except Reason (Result g m e) := do
  let some (count, left) := preflight e fuel | throw .limit
  match ho : e.omissions with
  | none => throw .scope
  | some omitted =>
    match hp : prepare g m with
    | .error _ => throw .reader
    | .ok (plan, fs) =>
      if fs.isEmpty then throw .plain
      if hn : e.filters = [] then throw .count else
        if e.filters.length != fs.length then throw .count
        if hf : e.filters = fs.map (fun f => (f.setting, f.name)) then
          match hr : readQ g m with
          | .error _ => throw .reader
          | .ok c =>
            let some j := c.at_ e.place | throw .position
            let some remaining := reserve c j count left | throw .limit
            match e.witness with
            | .loop l => inspectLoop c l ⟨remaining, 10000⟩
            | .trace tr => inspectTrace c.context tr ⟨remaining, 10000⟩
            let .ok (_, answersT) := answers g m | throw .reader
            let asked := answersT.map (·.brief)
            let out := outcome e
            let steps := c.refined.steps.setting
            let requests := c.refined.standings
            if h : ConfinedStatementV11.describes g m (StepStatementV11.scopeOf omitted) (e.filters.map Prod.fst)
                steps requests asked c.standings c.base.scope out = true then
              if ok : replay c e = true then
                let s : Summary := ⟨e, omitted, steps, requests, ConfinedStatementV11.pendingOf g m out, asked, c.standings⟩
                return ⟨s, ⟨rfl, ho, hn, ⟨plan, fs, hp, hf⟩,
                  ConfinedStatementV11.claim h (replay_sound ⟨hr, rfl⟩ ok)⟩⟩
              else throw (match e.witness with | .loop _ => .property | .trace _ => .trace)
            else throw .scope
        else throw .filters

theorem check_sound {g m e fuel r} (_ok : check g m e fuel = .ok r) : Sound g m e (view r) :=
  r.certified

end F0.V11.Compiled.ConfinedLoop
