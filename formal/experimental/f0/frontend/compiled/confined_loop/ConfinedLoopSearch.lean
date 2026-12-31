import ConfinedLoop
import Std.Data.TreeMap
import Std.Data.HashSet

/-!
Bounded proposal search for failures of eventuality and recurrence under
filters. Neither the explored fragment nor the fairness masks are trusted.
Only ConfinedLoop.check can produce the result. No negative search outcome
says anything about safety.
-/
namespace F0.V11.Compiled.ConfinedLoop.Search
open Surface (Graph)

inductive Stop where
  | reader | plain | unsupported | limit | fault | noLoop | rejected (reason : Reason)
  deriving DecidableEq, Repr

private structure Node where
  value : V
  stemRev : List V
  parent : Option Nat

private structure Pool where
  nodes : Array Node := #[]
  ids : Std.TreeMap V Nat V.cmp := {}
  truncated : Bool := false

private def maxNodes := 128

-- Keep every edge back into the fragment even when the frontier is full.
private def intern (p : Pool) (w : V) (stem : List V) (parent : Option Nat) : Pool × Option Nat :=
  match p.ids.get? w with
  | some i => (p, some i)
  | none =>
    let i := p.nodes.size
    if i ≥ maxNodes then ({ p with truncated := true }, none)
    else ({ p with nodes := p.nodes.push ⟨w, stem, parent⟩, ids := p.ids.insert w i }, some i)

private structure Edge where
  dst : Nat
  served : Nat

private structure Row extends Node where
  required : Nat
  edges : Array Edge

private def charge (r : Room) (ws : List V) (cost : Nat) : Except Stop Room :=
  (r.debit ws cost).mapError fun _ => .limit

-- Weak fairness needs either one disabled source or a taking edge.
-- Strong fairness needs a taking edge if enabled at ANY cycle source.
-- "Enabled" is computed before applying either kind of filter.
private def expand (c : ConfinedContext) : Except Stop (Array Row × Bool) := do
  let width := 1 + c.context.constraints.length
  let mut room ← charge ⟨1000000, 10000⟩ c.base.starts width
  let mut pool : Pool := {}
  for v in c.base.starts do
    let .ok yes := c.context.lets none v | throw .fault
    if yes then pool := (intern pool v [] none).1
  let mut rows : Array Row := #[]
  for i in [:maxNodes] do
    let some n := pool.nodes[i]? | break
    let v := n.value
    let .ok (raw, none) := c.base.look v | throw .fault
    room ← charge room raw width
    let mut required := 0
    let mut disabled := 0
    let mut actions : Array (Nat × List V) := #[]
    for (k, idx) in c.fairness.clauses.zipIdx do
      let .ok ws := c.fairness.changes k v | throw .fault
      room ← charge room ws (1 + raw.length)
      let bit : Nat := 1 <<< idx
      if !k.strong || !ws.isEmpty then required := required ||| bit
      if !k.strong && ws.isEmpty then disabled := disabled ||| bit
      actions := actions.push (bit, ws)
    -- Implicit stuttering never takes a non-stuttering action.
    let mut edges : Array Edge := #[⟨i, disabled⟩]
    for w in raw do
      if v.same w then continue
      let .ok yes := c.context.lets (some v) w | throw .fault
      if !yes then continue
      let (next, dst) := intern pool w (v :: n.stemRev) (some i)
      pool := next
      let some toId := dst | continue
      let mut served := disabled
      for (bit, ws) in actions do
        if mem w ws then served := served ||| bit
      edges := edges.push ⟨toId, served⟩
    rows := rows.push ({ toNode := n, required, edges } : Row)
  return (rows, pool.truncated)

private structure Walk where
  here : Nat
  required : Nat
  served : Nat
  tailRev : List V

-- Try every possible cycle head. A return with new fairness information
-- is a new vertex, so a fair closed walk may concatenate several cycles.
private def closeWalk (rows : Array Row) (eligible heads : Array Bool) (fuel : Nat) :
    Except Stop (Option (Loop V) × Nat) := do
  let mut left := fuel
  for start in [:rows.size] do
    unless heads[start]?.getD false do continue
    let some head := rows[start]? | throw .fault
    let mut todo : Array Walk := #[⟨start, 0, 0, []⟩]
    let mut seen : Std.HashSet (Nat × Nat × Nat) := {}
    for i in [:4096] do
      let some walk := todo[i]? | break
      let some row := rows[walk.here]? | throw .fault
      let required := walk.required ||| row.required
      for edge in row.edges do
        if left == 0 then throw .limit
        left := left - 1
        unless eligible[edge.dst]?.getD false do continue
        let served := walk.served ||| edge.served
        if edge.dst == start && (required &&& served) == required then
          return (some ⟨head.stemRev.reverse, head.value, walk.tailRev.reverse⟩, left)
        let key := (edge.dst, required, served)
        if seen.contains key then continue
        if todo.size ≥ 4096 then throw .limit
        seen := seen.insert key
        let some target := rows[edge.dst]? | throw .fault
        todo := todo.push ⟨edge.dst, required, served, target.value :: walk.tailRev⟩
  return (none, left)

private structure Goal where
  judged : JudgedQ
  target : Form Nat
  fromStart : Bool

private def goals (c : ConfinedContext) : Except Stop (Array Goal) := do
  let mut found : Array Goal := #[]
  let mut room := 4096
  for j in c.judged do
    let some rest := spendForm 128 room j.form | throw .limit
    room := rest
    for duty in j.duties do
      match duty with
      | .live (.always (.eventually q)) =>
        if q.still then found := found.push ⟨j, q, false⟩
      | .live (.eventually q) =>
        if q.still then found := found.push ⟨j, q, true⟩
      | _ => pure ()
  if found.isEmpty then throw .unsupported
  return found

-- For F q the chosen stem must also avoid q. For G F q only the cycle
-- must avoid it. A different stem may work when this bounded search fails.
private def candidates (goal : Goal) (rows : Array Row) : Except Stop (Array Bool × Array Bool) := do
  let mut keep : Array Bool := #[]
  let mut heads : Array Bool := #[]
  for row in rows do
    let .ok hit := goal.judged.now goal.target row.value | throw .fault
    keep := keep.push (!hit)
    let stemOK := match row.parent with
      | none => true
      | some i => heads[i]?.getD false
    heads := heads.push (!hit && (!goal.fromStart || stemOK))
  return (keep, heads)

def propose (g : Graph) (m : String) : Except Stop Evidence := do
  let .ok (plan, fs) := prepare g m | throw .reader
  if fs.isEmpty then throw .plain
  let .ok qs := queries plan | throw .reader
  if qs.isEmpty then throw .unsupported
  let .ok c := readQ g m | throw .reader
  if c.fairness.clauses.length > 32 then throw .limit
  let duties ← goals c
  let (rows, truncated) ← expand c
  let mut fuel := 250000
  for goal in duties do
    let (keep, heads) ← candidates goal rows
    let (loop?, left) ← closeWalk rows keep heads fuel
    fuel := left
    let some path := loop? | continue
    let .ok (_, responses) := answers g m | throw .reader
    let place := goal.judged.at_
    let out := ConfinedStatementV11.Outcome.refuted place path
    let pending := ConfinedStatementV11.pendingOf g m out
    let omitted := ConfinedStatementV11.retained plan c.refined.standings pending (responses.map (·.brief)) out
    return ⟨place, fs.map (fun f => (f.setting, f.name)), some omitted, .loop path⟩
  throw (if truncated then .limit else .noLoop)

def search (g : Graph) (m : String) : Except Stop (Σ e, Result g m e) := do
  let e ← propose g m
  let r ← (check g m e).mapError Stop.rejected
  return ⟨e, r⟩

def describe {g m e} (r : Result g m e) : String :=
  let s := view r
  let p := s.evidence.place
  s!"violation under filters={reprStr s.evidence.filters} omitted={reprStr s.omitted} property={p.position}:{p.index}"

end F0.V11.Compiled.ConfinedLoop.Search
