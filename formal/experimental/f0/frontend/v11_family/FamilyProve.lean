import FamilySafe
import V11Search

/-!
# The proof as one command

`family_safe p "graph.json" "model" "T"` comes after `family_read` with the same arguments, and takes nothing else. It declares:

- `p.safe`: `p.program N` starts and is safe, for all positive `N`;
- `p.every`: `FamilyClaim` for the source;
- `p.source`: `SourceStatementV11.Claim` for the source as it is, which follows from `p.every`.

The text of the program is `p.program` with `everyAtom` for the list of atoms, and the shape is the declared type of
the state. Neither is trusted: the kernel compares the text to `p.program` with `N` as a variable. It checks the small states in
parts, one theorem `p.part.i` for a few steps, so that a larger model takes more time and not more memory.
-/

namespace F0.V11.Family
open Surface FamilyStatementV11
open Lean Meta Elab Command

/-- The shape of a declared type, where `d` is the declaration of the type that varies. -/
def shapeOf (env : Env) (d : Nat) : Nat → Ty → MetaM Sh
  | 0, _ => throwError "the state type is too deep"
  | n + 1, t => match t with
    | .bool => pure .bool
    | .range lo hi => do
      let _ ← ofM "range size" (size env depth t)
      return .range lo hi
    | .data i => do
      if i == d then return .atom
      let rows ← ofM "constructors" (signature env i)
      pure (.data (← rows.mapM fun row => row.mapM fun (_, t) => shapeOf env d n t))
    -- V11Elab compiles a tuple as constructor zero with its components in order.
    | .tuple ts => return .data [← ts.mapM (shapeOf env d n)]
    -- V11 represents None as constructor 0 and Some as constructor 1 with one field.
    | .opt t => return .data [[], [← shapeOf env d n t]]
    | .set t => return .set (← shapeOf env d n t)
    | .map k v => do
      if sameTy depth k (.data d) then return .table (← shapeOf env d n v)
      let .data i := k | throwError "a map key outside the worker or fixed enum types"
      let rows ← ofM "key constructors" (signature env i)
      unless rows.all List.isEmpty do throwError "a map key with a payload"
      return .keyed rows.length (← shapeOf env d n v)
    | _ => throwError "the state holds a type that has no shape here"

mutual
partial def quoteSh : Sh → Lean.Expr
  | .bool => mkConst ``Sh.bool
  | .range lo hi => mkApp2 (mkConst ``Sh.range) (toExpr lo) (toExpr hi)
  | .atom => mkConst ``Sh.atom
  | .data rows => mkApp (mkConst ``Sh.data) <| listExpr (mkApp (mkConst ``List [0]) (mkConst ``Sh)) <|
      rows.map fun r => listExpr (mkConst ``Sh) (r.map quoteSh)
  | .set s => mkApp (mkConst ``Sh.set) (quoteSh s)
  | .table s => mkApp (mkConst ``Sh.table) (quoteSh s)
  | .covered s => mkApp (mkConst ``Sh.covered) (quoteSh s)
  | .ordered cap s => mkApp2 (mkConst ``Sh.ordered) (mkRawNatLit cap) (quoteSh s)
  | .keyed m s => mkApp2 (mkConst ``Sh.keyed) (mkRawNatLit m) (quoteSh s)
partial def listExpr (t : Lean.Expr) (es : List Lean.Expr) : Lean.Expr :=
  es.foldr (fun e l => mkApp3 (mkConst ``List.cons [0]) t e l) (mkApp (mkConst ``List.nil [0]) t)
end

section
variable [Elems]
mutual
/-- `fill` undone: the mark for the list of all `n` elements. -/
def unfill (n : Nat) : Core → Core
  | .lit v => if v.same (.list (atoms n)) then everyAtom else .lit v
  | .op o es => .op o (unfills n es)
  | .con t es => .con t (unfills n es)
  | .list es => .list (unfills n es)
  | .ite c a b => .ite (unfill n c) (unfill n a) (unfill n b)
  | .let_ a b => .let_ (unfill n a) (unfill n b)
  | .match_ e arms => .match_ (unfill n e) (unfillArms n arms)
  | .call f es => .call f (unfills n es)
  | .all d b => .all (unfill n d) (unfill n b)
  | .exists_ d b => .exists_ (unfill n d) (unfill n b)
  | .collect d b => .collect (unfill n d) (unfill n b)
  | e => e
def unfills (n : Nat) : List Core → List Core
  | [] => []
  | e :: es => unfill n e :: unfills n es
def unfillArms (n : Nat) : List (Pat × Option Core × Core) → List (Pat × Option Core × Core)
  | [] => []
  | (p, none, b) :: rest => (p, none, unfill n b) :: unfillArms n rest
  | (p, some g, b) :: rest => (p, some (unfill n g), unfill n b) :: unfillArms n rest
end

mutual
def unfillA (n : Nat) : Act → Act
  | .ret e => .ret (unfill n e)
  | .require c a => .require (unfill n c) (unfillA n a)
  | .let_ e a => .let_ (unfill n e) (unfillA n a)
  | .ite c a b => .ite (unfill n c) (unfillA n a) (unfillA n b)
  | .any d a => .any (unfill n d) (unfillA n a)
  | .arms ts => .arms (unfillAs n ts)
  | .call f es => .call f (unfills n es)
  | a => a
def unfillAs (n : Nat) : List Act → List Act
  | [] => []
  | a :: ts => unfillA n a :: unfillAs n ts
end
end

/-- Form a balanced search tree of points with the bits of their peers.
The kernel rechecks the induced predicate even if this proposal is wrong. -/
private def peerTree (entries : Array (V × Nat × Nat)) (start : Nat) : Nat → Peers
  | 0 => .empty
  | n + 1 =>
    let left := n / 2
    match entries[start + left]? with
    | some (x, bit, mask) =>
      .node x bit mask (peerTree entries start left) (peerTree entries (start + left + 1) (n - left))
    | none => .empty
termination_by n => n
decreasing_by all_goals omega

/-- Index the individual views of a replay. On a larger replay, also
record which pairs can be observed while another worker acts. -/
private def indexViews (S : Sh) (k : Nat) (states : List V) (key : V → V := id) : Peers := Id.run do
  let samples := states.map fun s => (List.range k).map fun i => key (point i S s)
  let mut bits : Std.TreeMap V Nat V.cmp := ∅
  for xs in samples do
    for x in xs do
      unless bits.contains x do bits := bits.insert x (if k == 1 then 1 else 1 <<< bits.size)
  let mut masks : Std.TreeMap V Nat V.cmp := ∅
  for xs in samples do
    for (x, i) in xs.zipIdx do
      for (y, j) in xs.zipIdx do
        if i != j then masks := masks.insert x (masks.getD x 0 ||| bits.getD y 0)
  let rows := bits.toArray.map fun (x, b) => (x, b, masks.getD x 0)
  return peerTree rows 0 rows.size

private def quotePeers : Peers → Lean.Expr
  | .empty => mkConst ``Peers.empty
  | .node x b m l r => mkApp5 (mkConst ``Peers.node) (toExpr x) (mkRawNatLit b) (mkRawNatLit m) (quotePeers l) (quotePeers r)

private def quoteReplay : Replay → Lean.Expr
  | .invariants => mkConst ``Replay.invariants
  | .workers rows => mkApp (mkConst ``Replay.workers) (quotePeers rows)
  | .pairs rows => mkApp (mkConst ``Replay.pairs) (quotePeers rows)
  | .split workers tables => mkApp2 (mkConst ``Replay.split) (quotePeers workers) (quotePeers tables)

/-- The model as compiled code and as terms. The code proposes and says why there is no proof, and the kernel decides. -/
structure Model where
  at_ : Nat → Program
  S : Sh
  keep : FilterAt
  rows : Replay
  P : Lean.Expr
  SE : Lean.Expr
  keepE : Lean.Expr
  limit : Limits
  /-- Where to put the parts of the proof. -/
  part : Name

def quoteLimits (l : Limits) : Lean.Expr :=
  mkApp2 (mkConst ``Limits.mk) (mkRawNatLit l.inv) (mkRawNatLit l.step)

/-- A small state, how many states come from it by more atoms, and those with one atom more. -/
inductive Grown where
  | node (u : V) (size : Nat) (next : List Grown)

def Grown.size : Grown → Nat | .node _ size _ => size

def someAtoms (k : Nat) : MessageData := if k == 1 then m!"1 atom" else m!"{k} atoms"

/-- In a trial only, look up each worker once. Check both directions
against the earlier lookups, even when two workers have the same key.
The proof uses the original all-pairs predicate. -/
private def trialPairs (lookup : V → Nat × Nat) (S : Sh) (N : Nat) (v : V) : Bool := Id.run do
  let mut seen : List (Nat × Nat) := []
  for i in (List.range N).reverse do
    let (bit, mask) := lookup (point i S v)
    if bit == 0 then return false
    for (b, m) in seen do
      if mask &&& b == 0 || m &&& bit == 0 then return false
    seen := (bit, mask) :: seen
  return true

private def Model.trialFilter (m : Model) : FilterAt :=
  match m.rows with
  | .pairs ps => trialPairs (fun x => ps.lookup x) m.S
  | .split ps tables =>
    trialPairs (fun x => if ps.has x then tables.lookup (tableKey m.S x) else (0, 0)) m.S
  | .invariants | .workers _ => m.keep

/-- Visit one population at a time so the first failure still has the fewest
atoms. On success, give each parent its children in enumeration order.
The proof checks the tree against `more` independently. -/
private def Model.level (m : Model) (init : Nat) :
    Nat → Nat → List V → Except (Nat × MessageData) (List Grown)
  | 0, _, us => .ok (us.map fun u => .node u 0 [])
  | n + 1, k, us => do
    let count := k + 1
    let p := m.at_ count
    let keep := m.trialFilter
    unless startsWell p (keep count) init do
      throw (count, m!"an invariant fails at the start with {someAtoms count}")
    let groups := us.map (more m.S keep k)
    let next := groups.flatten
    unless next.all (stepsWell p (keep count) m.limit count) do
      if next.all (stepsWell { p with deadlock := false } (keep count) m.limit count) then
        throw (count, m!"the invariants allow a state without a step, seen on {someAtoms count}")
      throw (count, m!"the invariants are not preserved by a step that involves {someAtoms count}")
    let mut rest ← m.level init n count next
    let mut roots := #[]
    for u in us, group in groups do
      let (children, tail) := rest.splitAt group.length
      let size := children.foldl (fun c g => c + 1 + g.size) 0
      roots := roots.push (Grown.node u size children)
      rest := tail
    return roots.toList

/-- A successful candidate already has the tree needed to split its proof. -/
def Model.trial (m : Model) (init : Nat) : Except (Nat × MessageData) (Model × List Grown) := do
  let roots ← m.level init m.limit.size 0 (pool m.S m.keep m.rows 0)
  return (m, roots)

/-- A theorem of its own holds about this many steps, so that the kernel needs little memory for each. Lean's heartbeat limit
counts for each of these theorems, as it does for theorems that somebody writes one after the other. -/
def steps : Nat := 24

abbrev Proof := StateT Nat MetaM

def Model.theorem_ (m : Model) (type value : Lean.Expr) : Proof Lean.Expr := do
  let name := m.part.num (← get)
  modify (· + 1)
  withCurrHeartbeats (declare name type value true)
  pure (mkConst name)

/-- `deep P S keep limit n k u = true`, in parts. -/
partial def Model.deep (m : Model) (n k : Nat) : Grown → Proof Lean.Expr | .node u size next => do
  let (nE, kE, uE, yes) := (mkRawNatLit n, mkRawNatLit k, toExpr u, mkConst ``Bool.true)
  let limit := quoteLimits m.limit
  let goal ← mkEq (mkAppN (mkConst ``Family.deep) #[m.P, m.SE, m.keepE, limit, nE, kE, uE]) yes
  if n ≤ 1 || size ≤ steps then return ← m.theorem_ goal (← evaluated goal)
  let parts ← next.mapM (m.deep (n - 1) (k + 1))
  withCurrHeartbeats do
  let (n', k') := (mkRawNatLit (n - 1), mkRawNatLit (k + 1))
  let step (w : Lean.Expr) := mkAppN (mkConst ``stepsWell) #[mkApp m.P k', mkApp m.keepE k', limit, k', w]
  let rest (w : Lean.Expr) := mkAppN (mkConst ``Family.deep) #[m.P, m.SE, m.keepE, limit, n', k', w]
  let both := mkLambda `w .default (mkConst ``V) (mkApp2 (mkConst ``Bool.and) (step (.bvar 0)) (rest (.bvar 0)))
  let mut all ← evaluated (← mkEq (← mkAppM ``List.all #[toExpr ([] : List V), both]) yes)
  let mut tail : List V := []
  for (.node w .., part) in (next.zip parts).reverse do
    let a := mkAppN (mkConst ``and_of) #[step (toExpr w), rest (toExpr w), ← evaluated (← mkEq (step (toExpr w)) yes), part]
    all := mkAppN (mkConst ``all_of) #[both, toExpr w, toExpr tail, a, all]
    tail := w :: tail
  let e ← evaluated (← mkEq (mkAppN (mkConst ``more) #[m.SE, m.keepE, kE, uE]) (toExpr tail))
  m.theorem_ goal (mkAppN (mkConst ``deep_of) #[m.P, m.SE, m.keepE, limit, n', kE, uE, toExpr tail, e, all])

def Model.checked (m : Model) (init : Lean.Expr) (grown : List Grown) : Proof Lean.Expr := do
  let b := m.limit.size
  let parts ← grown.mapM (m.deep b 0)
  withCurrHeartbeats do
  let (bE, zero, yes) := (mkRawNatLit b, mkRawNatLit 0, mkConst ``Bool.true)
  let limit := quoteLimits m.limit
  let both := mkAppN (mkConst ``Family.deep) #[m.P, m.SE, m.keepE, limit, bE, zero]
  let mut all ← evaluated (← mkEq (← mkAppM ``List.all #[toExpr ([] : List V), both]) yes)
  let mut tail : List V := []
  for (.node w .., part) in (grown.zip parts).reverse do
    all := mkAppN (mkConst ``all_of) #[both, toExpr w, toExpr tail, part, all]
    tail := w :: tail
  let e ← evaluated (← mkEq (mkAppN (mkConst ``pool) #[m.SE, m.keepE, quoteReplay m.rows, zero]) (toExpr tail))
  let whole ← evaluated (← mkEq (mkApp (mkConst ``Sh.whole) m.SE) yes)
  let starts ← withLocalDeclD `k (mkConst ``Nat) fun k => do
    let i ← mkAppM ``HAdd.hAdd #[k, mkNatLit 1]
    mkLambdaFVars #[k] (mkAppN (mkConst ``startsWell) #[mkApp m.P i, mkApp m.keepE i, init])
  let starts ← evaluated (← mkEq (← mkAppM ``List.all #[mkApp (mkConst ``List.range) bE, starts]) yes)
  let steps := mkAppN (mkConst ``steps_of) #[m.P, m.SE, m.keepE, quoteReplay m.rows, limit, toExpr tail, bE, e, all]
  let value := mkAppN (mkConst ``Checked.mk) #[m.P, m.SE, m.keepE, quoteReplay m.rows, limit, init, bE, whole, starts, steps]
  m.theorem_ (mkAppN (mkConst ``Checked) #[m.P, m.SE, m.keepE, quoteReplay m.rows, limit, init, bE]) value

/-- Compare the size of a state product with the existing replay search
budget before building any lists. This only orders proof attempts. -/
private def replayBudget : Nat := 10000

private def cap (n : Nat) : Nat := min n (replayBudget + 1)

private def power (n m : Nat) : Nat :=
  cap (n ^ min (replayBudget.log2 + 1) m)

mutual
private def valueCount (k : Nat) : Sh → Nat
  | .bool => 2
  | .range a b => cap (b + 1 - a).toNat
  | .atom => k
  | .ordered .. | .covered .. => 0
  | .table s => power (valueCount k s) k
  | .keyed m s => power (valueCount k s) m
  | .set s => power 2 (valueCount k s)
  | .data rows => rowCount k rows
private def rowCount (k : Nat) : List (List Sh) → Nat
  | [] => 0
  | r :: rs => cap (fieldCount k r + rowCount k rs)
private def fieldCount (k : Nat) : List Sh → Nat
  | [] => 1
  | s :: ss => cap (valueCount k s * fieldCount k ss)
end

/-- See the head of this file. -/
elab "family_safe " p:ident path:str model:str T:str : command => liftTermElabM do
  let (m, T, ns) := (model.getString, T.getString, p.getId)
  let g ← graphAt path.getString
  let (n, new) ← markedParts g m T
  let program := new.program
  if program.terminal.isSome then throwError "the model has a terminal predicate, which is not covered"
  unless new.more.isEmpty do throwError "the model has constraints, which are not covered"
  -- The text, with the list of atoms left out.
  let (fs, ts) := (unfills n program.prog.funcs, unfillAs n program.prog.acts)
  -- The shape of a state.
  let d ← ofOption "type" (declAt new.env T)
  let (typed, _, _) ← match front (linkModel new.env) (fun d => (.data d, false)) new.plan [] (entriesOf new.model) new.env new.defs with
    | .ok r => pure r
    | _ => throwError "state type"
  let shape ← shapeOf new.env d 32 typed.state
  unless boundsCovered program shape do throwError "the cutoff shape does not establish the state bounds"
  let (S, P, K, init) := (quoteSh shape, mkConst (ns ++ `program), mkConst (ns ++ `constraints), mkConst (ns ++ `start))
  let (next, invs, stuck) := (mkRawNatLit program.next, toExpr program.invariants, toExpr program.deadlock)
  let every (f : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := withLocalDeclD `N (mkConst ``Nat) fun N => do
    mkLambdaFVars #[N] (← evaluated (← f N))
  let part (field : Name) (e : Lean.Expr) := every fun N => do mkEq (← mkAppM field #[mkApp P N]) e
  let list (field f : Name) (e : Lean.Expr) := every fun N => do
    mkEq (← mkAppM field #[← mkAppM ``Program.prog #[mkApp P N]]) (← mkAppM f #[N, e])
  let uniform ← mkAppM ``Uniform.mk #[← list ``Prog.funcs ``fills (toExpr fs), ← list ``Prog.acts ``fillAs (toExpr ts), ← part ``Program.next next,
    ← part ``Program.invariants invs, ← part ``Program.deadlock stuck,
    ← part ``Program.terminal (toExpr (none : Option Nat))]
  let ranges ← every fun N => do mkEq (← mkAppM ``boundsCovered #[mkApp P N, S]) (mkConst ``Bool.true)
  let free ← every fun N => do mkEq (mkApp K N) (toExpr ([] : List Constraint))
  let no {α} (why : MessageData) : MetaM α := throwError "{m} is not proved for every {T}: {why}"
  let width := Family.bound fs ts shape program.next new.init program.invariants program.deadlock
  let some full := width .invariants
    | no "no fixed number of atoms decides a step"
  let at_ (k : Nat) : Program := { program with prog := { program.prog with funcs := fills k fs, acts := fillAs k ts } }
  let candidate (rows : Replay) (limit : Limits) : Model :=
    { at_, S := shape, rows, keep := retain at_ shape program.invariants rows, P, SE := S,
      limit, keepE := mkAppN (mkConst ``retain) #[P, S, invs, quoteReplay rows], part := ns ++ `part }
  let replay (k : Nat) : Option (List V) := do
    let p := at_ k
    let .done starts false := run p.prog budget [] (.call new.init []) | none
    let .closed states := Search.explore ⟨{ p with starts := compact starts }, []⟩ replayBudget | none
    return states
  let code := candidate .invariants full
  -- Attach the same replay diagnostics whichever check ran first.
  let replayProof (_ : Unit) : Except (MessageData → MessageData) (Model × List Grown) := do
    -- Try the one-worker execution graph. Only the values enter the proof.
    -- Lean still checks all starts, all combinations and all successors.
    let some states := replay 1 | throw id
    let rows := Replay.workers (indexViews shape 1 states)
    let some one := width rows | throw id
    let retry := candidate rows one
    match retry.trial new.init with
    | .ok result => return result
    | .error (count, _) =>
      let reason := fun (why : MessageData) => m!"{why}. The one-worker views do not suffice with {someAtoms count}"
      let some samples := replay 3 | throw reason
      let peers := indexViews shape 3 samples
      let pairs := Replay.pairs peers
      let some both := width pairs | throw reason
      -- A worker can observe an action by a different worker. Try the
      -- individual views from this same replay if they save a witness.
      if one.size < both.size then
        let singles := Replay.workers peers
        let projected := candidate singles one
        if let .ok result := projected.trial new.init then return result
        -- Separating shared fields from worker pairs admits more states.
        -- Try this only when it reduces the bound. Keep full pairs as fallback.
        let split := Replay.split peers (indexViews shape 3 samples (tableKey shape))
        if let some smaller := width split then
          if smaller.size < both.size then
            let separate := candidate split smaller
            if let .ok result := separate.trial new.init then return result
      let paired := candidate pairs both
      (paired.trial new.init).mapError fun (k, _) why =>
        m!"{reason why}. The pair views do not suffice with {someAtoms k}"
  let direct (_ : Unit) := (code.trial new.init).mapError Prod.snd
  -- Even a small shared product can grow sharply when adding the first
  -- pair of workers. Count only sizes that the direct check would visit.
  let preferReplay := valueCount 0 shape > replayBudget || valueCount (min full.size 2) shape > replayBudget
  let attempt : Except MessageData (Model × List Grown) := if preferReplay then
      match replayProof () with
      | .ok a => .ok a
      | .error explain => (direct ()).mapError explain
    else
      match direct () with
      | .ok a => .ok a
      | .error why => (replayProof ()).mapError (· why)
  let (code, grown) ← match attempt with
    | .ok a => pure a
    | .error why => no why
  let (rows, b) := (code.rows, code.limit.size)
  let (checked, _) ← (code.checked init grown).run 0
  withCurrHeartbeats do
  let limits := quoteLimits code.limit
  let bounded ← evaluated (← mkEq (mkAppN (mkConst ``Family.bound) #[toExpr fs, toExpr ts, S, next, init, invs, stuck, quoteReplay rows]) (← mkAppM ``Option.some #[limits]))
  let safe := mkAppN (mkConst ``safe_every) #[P, toExpr fs, toExpr ts, S, next, init, invs, stuck, K, uniform, free, ranges, quoteReplay rows, limits, bounded, checked]
  declare (ns ++ `safe) (← safeGoal P K init) safe true
  -- How it is proved. The kernel has just checked both limits whose maximum is printed here.
  logInfo m!"cutoff-enumeration (bound={b})"
  -- The claims.
  let claimed := mkApp (mkConst (ns ++ `claimed)) (mkConst (ns ++ `safe))
  declare (ns ++ `every) (← inferType claimed) claimed true
  let [own] := domains g m T | throwError "atoms"
  let graph := mkConst (ns ++ `graph)
  let is ← evaluated (← mkEq (← mkAppM ``domains #[graph, toExpr m, toExpr T]) (toExpr [own]))
  let source ← mkAppM ``at_source #[mkConst (ns ++ `every), is]
  declare (ns ++ `source) (← inferType source) source true

end F0.V11.Family
