import FamilySet
import FamilyInduct
import FamilyProve
import FamilyControls

/-!
# The proof from an inductive invariant as one command

`family_symbolic p "graph.json" "model" "T"` comes after `family_read` with the same arguments, and takes nothing else. It declares what
`family_safe` does, `p.safe`, `p.every` and `p.source`, with the size left symbolic.
For bounded state fields, `Control.prove` splits the finite controls and leaves data symbolic too.

The clauses are the declared invariants and the list that the author calls `inductive` in the source, if there is one. The search for
certificates is not trusted and nothing in it looks at a name of the source. The kernel compares the text to `p.program` with
`N` as a variable, computes the obligations itself, and checks a certificate for each, one theorem `p.goal.i` for each.
-/

namespace F0.V11.Family
open Surface FamilyStatementV11
open Lean Meta Elab Command

deriving instance ToExpr for Kd
deriving instance ToExpr for Cell
deriving instance ToExpr for Form
deriving instance ToExpr for Hyp
deriving instance ToExpr for Goal
deriving instance ToExpr for Cert

/-! ## The search -/

/-- A formula at hand, with a number that stays when others come. -/
structure Known where
  id : Nat
  hyp : Hyp

/-- A certificate that names facts by their numbers, and names by when they came. -/
inductive Tree where
  | take (src name : Nat) (new : List Nat) (t : Tree)
  | use (src name : Nat) (new : List Nat) (t : Tree)
  | same (i j yes no : Nat) (a b : Tree)
  | split (src : Nat) (left right : List Nat) (a b : Tree)
  | absurd

structure Search where
  S : Kd
  facts : Array Known
  /-- The names at hand. -/
  names : List Nat
  /-- Quantified facts that were taken, or used at a name. -/
  done : List (Nat × Nat) := []

/-- The search gives up at this many names in one goal, or this many steps. -/
def mostNames : Nat := 16
def mostSteps : Nat := 20000

structure Count where
  id : Nat
  name : Nat
  steps : Nat := 0

/-- A proof with the facts and the names that it needs, or the facts that it is left with. -/
abbrev Found := Except (Array Known) (Tree × List Nat × List Nat)

def sameHyp (h k : Hyp) : Bool := toString (repr' h) == toString (repr' k)
where
  repr' (h : Hyp) : String := form h.names h.form
  form (σ : List Nat) : Form → String
    | .tt => "tt"
    | .ff => "ff"
    | .mem c ts => s!"in {cell σ c} {ts}"
    | .non c ts => s!"out {cell σ c} {ts}"
    | .same i j => s!"same {look σ i} {look σ j}"
    | .diff i j => s!"diff {look σ i} {look σ j}"
    | .and a b => s!"({form σ a} and {form σ b})"
    | .or a b => s!"({form σ a} or {form σ b})"
    | .all a => s!"all {σ.length} {σ} {under a}"
    | .ex a => s!"ex {σ.length} {σ} {under a}"
  under : Form → String
    | .tt => "tt"
    | .ff => "ff"
    | .mem c ts => s!"in {c.path} {c.key} {ts}"
    | .non c ts => s!"out {c.path} {c.key} {ts}"
    | .same i j => s!"same {i} {j}"
    | .diff i j => s!"diff {i} {j}"
    | .and a b => s!"({under a} and {under b})"
    | .or a b => s!"({under a} or {under b})"
    | .all a => s!"all {under a}"
    | .ex a => s!"ex {under a}"
  cell (σ : List Nat) (c : Cell) : String := s!"{c.path} {c.key.map (look σ)}"

def Search.hyps (s : Search) : List Hyp := s.facts.toList.map (·.hyp)

/-- The facts of a contradiction, if there is one. -/
def Search.contradiction (s : Search) : Option (List Nat) := Id.run do
  let r := reps s.hyps
  let sames := s.facts.toList.filterMap fun f => match f.hyp.form with
    | .same .. => some f.id
    | _ => none
  for f in s.facts do
    if f.hyp.clash s.S r s.hyps then
      let others := match f.hyp.form with
        | .mem c _ | .non c _ => (List.range ((c.size s.S).getD 0)).filterMap fun t =>
          (s.facts.find? fun g => g.hyp.bars r f.hyp.names c t).map (·.id)
        | _ => []
      return some ((f.id :: others ++ sames).eraseDups)
  return none

def Search.add (s : Search) (hs : List Hyp) : StateM Count (Search × List Nat) := do
  let mut facts := s.facts
  let mut ids := []
  for h in hs do
    let id := (← get).id
    modify fun c => { c with id := id + 1 }
    facts := facts.push ⟨id, h⟩
    ids := ids ++ [id]
  pure ({ s with facts }, ids)

/-- The names of cells of one map that some formula at hand speaks of. -/
def Search.keys (s : Search) : List (List Nat × Nat) := s.facts.toList.filterMap fun f => match f.hyp.form with
  | .mem ⟨p, some k⟩ _ | .non ⟨p, some k⟩ _ => some (p, look f.hyp.names k)
  | _ => none

mutual
partial def Search.run (s : Search) : StateM Count Found := do
  modify fun c => { c with steps := c.steps + 1 }
  if let some used := s.contradiction then return .ok (.absurd, used, [])
  if (← get).steps > mostSteps then return .error s.facts
  let has (h : Hyp) := s.facts.any fun f => sameHyp f.hyp h
  -- An atom that is promised.
  for f in s.facts do
    if let .ex a := f.hyp.form then
      unless s.done.any (·.1 == f.id) do
        if s.names.length ≥ mostNames then return .error s.facts
        let n := (← get).name
        modify fun c => { c with name := n + 1 }
        let (s', new) ← { s with names := s.names ++ [n], done := (f.id, n) :: s.done }.add (flat (f.hyp.names ++ [n]) a)
        return (← s'.run).map fun (t, used, names) =>
          if used.any new.contains || names.contains n then (.take f.id n new t, f.id :: used, names) else (t, used, names)
  -- A formula about all atoms, at each name.
  for f in s.facts do
    if let .all a := f.hyp.form then
      for n in s.names do
        unless s.done.contains (f.id, n) do
          let s := { s with done := (f.id, n) :: s.done }
          let hs := flat (f.hyp.names ++ [n]) a
          if hs.all has then return ← s.run
          let (s', new) ← s.add hs
          return (← s'.run).map fun (t, used, names) =>
            if used.any new.contains then (.use f.id n new t, f.id :: used, n :: names) else (t, used, names)
  -- One of two formulas: first where one of them is refuted at once.
  let mut open_ := []
  for f in s.facts do
    if let .or a b := f.hyp.form then
      let (a, b) := (flat f.hyp.names a, flat f.hyp.names b)
      unless a.all has || b.all has do open_ := open_ ++ [(f, a, b)]
  for (f, a, b) in open_ do
    let quick (hs : List Hyp) := { s with facts := s.facts ++ (hs.map (Known.mk 0)).toArray }.contradiction.isSome
    if quick a || quick b then return ← s.divide f a b
  -- Two names of which the formulas at hand say something about one map.
  let r := reps s.hyps
  for (p, i) in s.keys do
    for (q, j) in s.keys do
      if i < j && eqs p q && !Nat.beq (r i) (r j) && !has ⟨[i, j], .diff 0 1⟩ && !has ⟨[j, i], .diff 0 1⟩ &&
          !s.facts.any (fun f => match f.hyp.form with
            | .diff x y => let (x, y) := (look f.hyp.names x, look f.hyp.names y); (x == i && y == j) || (x == j && y == i)
            | _ => false) then
        let (yes, y) ← s.add [⟨[i, j], .same 0 1⟩]
        let (no, n) ← s.add [⟨[i, j], .diff 0 1⟩]
        match ← yes.run with
        | .error e => return .error e
        | .ok (a, used, names) =>
          unless used.any y.contains do return .ok (a, used, names)
          match ← no.run with
          | .error e => return .error e
          | .ok (b, used', names') =>
            unless used'.any n.contains do return .ok (b, used', names')
            return .ok (.same i j (y.headD 0) (n.headD 0) a b, used ++ used', i :: j :: names ++ names')
  if let (f, a, b) :: _ := open_ then return ← s.divide f a b
  return .error s.facts

partial def Search.divide (s : Search) (f : Known) (a b : List Hyp) : StateM Count Found := do
  let (left, l) ← s.add a
  let (right, r) ← s.add b
  match ← left.run with
  | .error e => return .error e
  | .ok (t, used, names) =>
    unless used.any l.contains do return .ok (t, used, names)
    match ← right.run with
    | .error e => return .error e
    | .ok (u, used', names') =>
      unless used'.any r.contains do return .ok (u, used', names')
      return .ok (.split f.id l r t u, f.id :: used ++ used', names ++ names')
end

/-- The certificate with places for numbers. -/
def Tree.cert (facts names : List Nat) : Tree → Cert
  | .take f n new t => .take (facts.idxOf f) (t.cert (facts ++ new) (names ++ [n]))
  | .use f n new t => .use (facts.idxOf f) (names.idxOf n) (t.cert (facts ++ new) names)
  | .same i j y n a b => .same (names.idxOf i) (names.idxOf j) (a.cert (facts ++ [y]) names) (b.cert (facts ++ [n]) names)
  | .split f l r a b => .split (facts.idxOf f) (a.cert (facts ++ l) names) (b.cert (facts ++ r) names)
  | .absurd => .absurd

def Goal.search (S : Kd) (g : Goal) : Except (Array Known) Cert :=
  let n := g.hyps.length
  let facts := (g.hyps.zipIdx.map fun (h, i) => Known.mk i h).toArray
  let (r, _) := (Search.run { S, facts, names := List.range g.names }).run ⟨n, g.names, 0⟩
  r.map fun (t, _, _) => t.cert (List.range n) (List.range g.names)

partial def Cert.size : Cert → Nat
  | .take _ c | .use _ _ c => c.size + 1
  | .same _ _ a b | .split _ a b => a.size + b.size + 1
  | .absurd => 1

/-! ## The text of a model -/

/-- The kind of a shape. -/
partial def kdOf : Sh → MetaM Kd
  | .bool => pure .bool
  | .atom => pure .name
  | .table s => return .map (← kdOf s)
  | .ordered .. => throwError "an ordered local is only used in the cutoff proof"
  | .covered _ => throwError "covered tables are only used for the cutoff deadlock proof"
  | .keyed _ _ => throwError "a map with fixed keys has no kind here"
  | .range .. => throwError "an integer range has no kind here"
  | .data rows => do
    if rows.all (·.isEmpty) then return .enum rows.length
    let [row] := rows | return .variant
    return .struct (← row.mapM kdOf)
  | .set _ => throwError "the state holds a set, which has no kind here"

/-- What a cell is called in the source, and its constructors. For the report only. -/
partial def cellName (env : Env) (t : Ty) : List Nat → String × Option Ty
  | [] => ("", some t)
  | i :: path =>
    let field := match t with
      | .data d => match signature env d with
        | .ok [row] => nth row i
        | _ => none
      | .tuple ts => (nth ts i).map fun u => (toString i, u)
      | _ => none
    match field with
    | some (x, u) => let (rest, u) := cellName env u path; (if path.isEmpty then x else s!"{x}.{rest}", u)
    | none => ("?", none)

def constructors (env : Env) : Ty → List String
  | .bool => ["false", "true"]
  | .data d => match nth env.decls d with
    | some (_, .variant cs) => cs.map (·.name.text)
    | _ => []
  | _ => []

def say (env : Env) (state : Ty) (h : Hyp) : String :=
  let atom (k : Nat) := s!"#{k}"
  let cell (inner : Nat → String) (c : Cell) (ts : List Nat) : String × String :=
    let (x, t) := cellName env state c.path
    let t := match c.key, t with
      | some _, some (.map _ t) => some t
      | _, t => t
    let names := (t.map (constructors env)).getD []
    (match c.key with | some k => s!"{x}[{inner k}]" | none => x, ", ".intercalate (ts.map fun i => (nth names i).getD s!"{i}"))
  let rec go (inner : Nat → String) (d : Nat) : Form → String
    | .tt => "true"
    | .ff => "false"
    | .mem c ts => let (x, ts) := cell inner c ts; s!"{x} in \{{ts}}"
    | .non c ts => let (x, ts) := cell inner c ts; s!"{x} not in \{{ts}}"
    | .same i j => s!"{inner i} = {inner j}"
    | .diff i j => s!"{inner i} != {inner j}"
    | .and a b => s!"({go inner d a} and {go inner d b})"
    | .or a b => s!"({go inner d a} or {go inner d b})"
    | .all a => s!"(all x{d}: {go (fun k => if k == d then s!"x{d}" else inner k) (d + 1) a})"
    | .ex a => s!"(some x{d}: {go (fun k => if k == d then s!"x{d}" else inner k) (d + 1) a})"
  go (fun k => atom (look h.names k)) h.names.length h.form

/-- What each goal is about, in the order of `obligations`. -/
def labels (t : Script) (clauses : List String) : List String :=
  let each (what : String) (o : Option (List Path)) := (o.getD []).flatMap fun _ => clauses.map fun c => s!"{c} {what}"
  ["there is no first state"] ++ each "does not hold in a first state" (paths t.fs t.ts t.S fuel 0 [] t.init) ++
    (if t.stuck then ["a state without a step"] else []) ++ each "does not hold after a step" (paths t.fs t.ts t.S fuel 0 [.state] t.next)

/-- What a model asks to be proved. The kernel has seen nothing of it yet. -/
structure Asked where
  script : Script
  next : Nat
  invariants : List Nat
  /-- The clauses that are no declared invariants. -/
  more : List Core
  goals : List Goal
  /-- For the report: what a goal is about, and how a fact reads. -/
  about : List String
  say : Hyp → String

/-- The compiler can fold an entire record or map to one literal. -/
private partial def integerValues : V → List V
  | .int i => [.int i]
  | .con _ vs | .list vs => vs.flatMap integerValues
  | _ => []

/-- Integer keys have no finite type domain. Use just the literal integers
in a direct initializer as candidate slots. Any other write must fail closure. -/
private partial def literals : Core → List V
  | .lit v => integerValues v
  | .op _ es | .con _ es | .list es => es.flatMap literals
  | _ => []

def layoutOf (new : Parts) (T : String) : MetaM Control.Layout := do
  -- The kind of a state.
  let d ← ofOption "type" (declAt new.env T)
  let (typed, _, _) ← match front (link new.env) (fun d => (.data d, false)) new.plan [] (entriesOf new.model) new.env new.defs with
    | .ok r => pure r
    | _ => throwError "state type"

  let integers := match nth new.program.prog.acts new.init with
    | some (.ret e) => literals e
    | _ => []
  return ⟨new.env, new.rows, d, typed.state, integers⟩

/-- Resolve the shape after routing fixed keys to the collection checker. -/
def stateShape (layout : Control.Layout) : MetaM (Sh × Ty) := do
  let shape ← shapeOf layout.env layout.varying 32 layout.state
  return (shape, layout.state)

/-- Read the obligations of a model, or say why there are none. -/
def taskOf (g : Graph) (m T : String) (n : Nat) (new : Parts) (shape : Sh) (state : Ty) : MetaM Asked := do
  let program := new.program
  let no {α} (why : MessageData) : MetaM α := throwError "{m} is not proved for every {T}: {why}"
  let (fs, ts) := (unfills n program.prog.funcs, unfillAs n program.prog.acts)
  let S ← kdOf shape
  -- The clauses: what is declared, and what the author calls inductive.
  let name (i : Nat) := ((nth new.env.funcs i).map (·.item.name.text)).getD s!"function {i}"
  let some own := bodies fs program.invariants | throwError "invariants"
  let (more, moreNames) ← match ← inductiveOf g m with
    | none => pure ([], [])
    | some e => do
      let (n, asked) ← markedParts g m T (some e)
      let some bs := bodies (unfills n asked.program.prog.funcs) asked.program.invariants | throwError "inductive"
      pure (bs, asked.program.invariants.map name)
  let some initial := nth ts new.init | throwError "init"
  let some step := nth ts program.next | throwError "next"
  let t : Script := { fs, ts, S, clauses := own ++ more, init := initial, next := step, stuck := program.deadlock }
  for (e, x) in t.clauses.zip (program.invariants.map name ++ moreNames) do
    let some .bool := kd fs fuel [S] e | no m!"{x} says something that no formula here can say"
  unless t.fine do no "an expression of the model has no kind here"
  let some goals := obligations t | no "a guard or a clause says something that no formula here can say"
  pure { script := t, next := program.next, invariants := program.invariants, more, goals,
         about := labels t (program.invariants.map name ++ moreNames), say := say new.env state }

/-- Find a certificate for each goal, or say which goal has none. -/
def Asked.prove (t : Asked) (m T : String) : MetaM (List Cert) := do
  let mut certs := []
  for (g, i) in t.goals.zipIdx do
    match g.search t.script.S with
    | .ok c => certs := certs ++ [c]
    | .error left =>
      let facts := left.toList.filterMap fun f => match f.hyp.form with
        | .mem .. | .non .. | .same .. | .diff .. => some m!"  {t.say f.hyp}"
        | _ => none
      let what := (nth t.about i).getD "?"
      throwError "{m} is not proved for every {T}: {what}, for all that the clauses say. This is no counterexample. What is left:\n{MessageData.joinSep facts "\n"}"
  pure certs

/-! ## The command -/

private def proveClauses (ns : Name) (m T : String) (task : Asked) : MetaM Unit := do
  let certs ← task.prove m T
  let { script := t, next, invariants, more, goals, .. } := task
  let textE := ns ++ `text
  let value ← mkAppM ``Script.mk #[toExpr t.fs, toExpr t.ts, toExpr t.S, toExpr t.clauses, toExpr t.init, toExpr t.next, toExpr t.stuck]
  declare textE (mkConst ``Script) value false
  let tE := mkConst textE
  let (P, K, initE) := (mkConst (ns ++ `program), mkConst (ns ++ `constraints), mkConst (ns ++ `start))
  let (nextE, invs, stuck) := (mkRawNatLit next, toExpr invariants, mkApp (mkConst ``Script.stuck) tE)
  let every (f : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := withLocalDeclD `N (mkConst ``Nat) fun N => do
    mkLambdaFVars #[N] (← evaluated (← f N))
  let part (field : Name) (e : Lean.Expr) := every fun N => do mkEq (← mkAppM field #[mkApp P N]) e
  let list (field f : Name) (e : Lean.Expr) := every fun N => do
    mkEq (← mkAppM field #[← mkAppM ``Program.prog #[mkApp P N]]) (← mkAppM f #[N, e])
  let uniform ← mkAppM ``Uniform.mk #[← list ``Prog.funcs ``fills (← mkAppM ``Script.fs #[tE]), ← list ``Prog.acts ``fillAs (← mkAppM ``Script.ts #[tE]),
    ← part ``Program.next nextE, ← part ``Program.invariants invs,
    ← part ``Program.deadlock stuck, ← part ``Program.terminal (toExpr (none : Option Nat))]
  let plain ← part ``Program.bounded (mkConst ``Bool.false)
  let free ← every fun N => do mkEq (mkApp K N) (toExpr ([] : List Constraint))
  let yes := mkConst ``Bool.true
  let SE ← mkAppM ``Script.S #[tE]
  -- One theorem for each goal. Lean's heartbeat limit counts for each.
  let mut closes ← mkAppOptM ``closes_nil #[some SE]
  for ((g, c), i) in ((goals.zip certs).zipIdx).reverse do
    let goal := ns ++ `goal |>.num i
    let type ← mkEq (← mkAppM ``Goal.closes #[SE, toExpr g, toExpr c]) yes
    withCurrHeartbeats do declare goal type (← evaluated type) true
    closes ← mkAppM ``closes_cons #[toExpr c, mkConst goal, closes]
  withCurrHeartbeats do
  let gsE := toExpr goals
  let listed ← evaluated (← mkEq (← mkAppM ``obligations #[tE]) (← mkAppM ``Option.some #[gsE]))
  let closesT ← mkAppM ``Closes #[SE, gsE]
  let found ← mkAppOptM ``Exists.intro #[none, some (← withLocalDeclD `gs (← inferType gsE) fun gs => do
      mkLambdaFVars #[gs] (Lean.mkAnd (← mkEq (← mkAppM ``obligations #[tE]) (← mkAppM ``Option.some #[gs])) (← mkAppM ``Closes #[SE, gs]))),
    some gsE, some (mkApp4 (mkConst ``And.intro) (← inferType listed) closesT listed closes)]
  let moreE := toExpr more
  let declared ← withLocalDeclD `more (← inferType moreE) fun x => do
    let lhs (x : Lean.Expr) : MetaM Lean.Expr := do
      let add ← withLocalDeclD `bs (← inferType moreE) fun b => do mkLambdaFVars #[b] (← mkAppM ``HAppend.hAppend #[b, x])
      mkAppM ``Option.map #[add, ← mkAppM ``bodies #[← mkAppM ``Script.fs #[tE], invs]]
    let rhs ← mkAppM ``Option.some #[← mkAppM ``Script.clauses #[tE]]
    let pred ← mkLambdaFVars #[x] (← mkEq (← lhs x) rhs)
    mkAppOptM ``Exists.intro #[none, some pred, some moreE, some (← evaluated (← mkEq (← lhs moreE) rhs))]
  let at_ (i : Lean.Expr) (field : Name) : MetaM Lean.Expr := do
    evaluated (← mkEq (← mkAppM ``nth #[← mkAppM ``Script.ts #[tE], i]) (← mkAppM ``Option.some #[← mkAppM field #[tE]]))
  let settled := mkAppN (mkConst ``Settled.mk) #[tE, invs, nextE, initE, ← at_ nextE ``Script.next, ← at_ initE ``Script.init, declared,
    ← evaluated (← mkEq (← mkAppM ``Kd.full #[SE]) yes), ← evaluated (← mkEq (← mkAppM ``Script.fine #[tE]) yes), found]
  let safe := mkAppN (mkConst ``safe_symbolic) #[mkConst ``atomElems, P, K, tE, nextE, initE, invs, uniform, plain, free, settled]
  declare (ns ++ `safe) (← safeGoal P K initE) safe true
  logInfo m!"symbolic-preservation (clauses={t.clauses.length}, inductive={more.length}, goals={goals.length}, moves={(certs.map Cert.size).foldl (· + ·) 0})"

/-- A gap in the reader is enough to prevent an every-size proof. Check
the actual source with fresh names, including any guards before the choice. -/
private def setGap (g : Graph) (m T : String) (ls : List Surface.Ident) : Bool :=
  !ls.isEmpty && fresh g T ls && match readC (withAtoms g m T ls) m with
    | .error (.gap (.frame "set budget")) => true
    | _ => false

/-- The obstruction is to loading all sizes. It says nothing about a
property violation in any successfully loaded model. -/
private theorem setGap_prevents_family {g m T ls scope ks pending dl}
    (hit : setGap g m T ls = true) : ¬ FamilyClaim g m T scope ks pending dl := by
  intro claim
  simp only [setGap, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hit
  obtain ⟨⟨nonempty, free⟩, gap⟩ := hit
  obtain ⟨_, _, _, _, ⟨loaded, _⟩, _, _⟩ := claim.every _ (List.length_pos_iff.mpr nonempty) ls rfl free
  rw [loaded] at gap
  cases gap

/-- With at least two values per key, this many keys exceed the streaming
map budget. The presence of `maps` only selects a probe. Only the kernel's
evaluation of the resized source can establish a gap, never a violation. -/
private def checkMapBudget (ns : Name) (g : Graph) (m T : String) (program : Program) : MetaM Unit := do
  unless ((toExpr program.prog.acts).find? (·.isConstOf ``Op.maps)).isSome ||
      ((toExpr program.prog.funcs).find? (·.isConstOf ``Op.maps)).isSome do return
  let size := mostMaps.log2 + 1
  let names := freshNames g T (domains g m T).flatten size
  let test ← mkAppM ``setGap #[mkConst (ns ++ `graph), toExpr m, toExpr T, toExpr names]
  if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) test (mkConst ``Bool.true) then
    throwError "the reader exceeds the set budget at {names.length} atoms of {T}"

/-- An open key domain cannot be split into individual slots. Try a
single arbitrary list for a map when there are no state clauses to track. -/
private def partialMap (new : Parts) (T : String) : Bool := Id.run do
  unless new.program.invariants.isEmpty do return false
  let some (.ret (.lit (.con 0 [.list []]))) := nth new.program.prog.acts new.init | return false
  let some d := declAt new.env T | return false
  let .ok (typed, _, _) := front (link new.env) (fun d => (.data d, false)) new.plan [] (entriesOf new.model) new.env new.defs
    | return false
  let .data i := typed.state | return false
  let .ok [[(_, .map (.data k) _)]] := signature new.env i | return false
  return k == d

/-- See the head of this file. -/
elab "family_symbolic " p:ident path:str model:str T:str : command => liftTermElabM do
  let (m, T, ns) := (model.getString, T.getString, p.getId)
  let g ← graphAt path.getString
  let (n, new) ← markedParts g m T
  if new.program.terminal.isSome then throwError "the model has a terminal predicate, which is not covered"
  unless new.more.isEmpty do throwError "the model has constraints, which are not covered"
  if new.program.bounded then
    Control.prove ns new.program (checkMapBudget ns g m T new.program)
  else if partialMap new T then
    Control.prove ns new.program (pure ()) (mapCase := true)
  else
    let layout ← layoutOf new T
    if layout.hasFixedCollection then
      Control.prove ns new.program (pure ()) (some layout)
    else
      let (shape, state) ← stateShape layout
      match shape with
      | .data [[.set .atom]] => Sets.prove ns new.program
      | _ => proveClauses ns m T (← taskOf g m T n new shape state)
  -- The claims.
  let claimed := mkApp (mkConst (ns ++ `claimed)) (mkConst (ns ++ `safe))
  declare (ns ++ `every) (← inferType claimed) claimed true
  let [own] := domains g m T | throwError "atoms"
  let graph := mkConst (ns ++ `graph)
  let is ← evaluated (← mkEq (← mkAppM ``domains #[graph, toExpr m, toExpr T]) (toExpr [own]))
  let source ← mkAppM ``at_source #[mkConst (ns ++ `every), is]
  declare (ns ++ `source) (← inferType source) source true

end F0.V11.Family
