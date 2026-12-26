import SymGrammar
import SymTerm
import SymAudit
import SymRead
import SourceStatementV11
import StepStatementV11
import RefineStatementV11
import V11RefineQuote
import CanonicalQuote

/-!
# Is a symbolic proof general?

The kernel accepts a proof that lists the states in some form as gladly as one by a relation. This module tells them
apart, for the audit of a root. It decides nothing about what is true.

Only what is recognised is `general`, and everything else is `unclassified`. A certificate is read from the proof term by the
kernel (`SymTerm`), so no code of the proof runs. The skeleton and the predicates of the hint have to be in the grammar of
`SymGrammar`. Then the certificate is followed as the kernel follows it, and what is left of the state at each leaf is
held against what each duty depends on.
-/

namespace F0.V11.Sym.General

/-! ## The replay

This follows a certificate as `check` does. Nothing here decides whether it is accepted: the kernel has done that.
Wherever the two could part, for example if a tree has another number of cases than its move opens, the replay stops,
and the form of a proof that cannot be replayed is `unclassified`. -/

structure Place where
  T : Tables
  frames : List Frame := []
  /-- The cube of the arbitrary state, before any case, and its cells that can differ. Empty for the starts. -/
  root : Cube := ⟨[], []⟩
  cells : List Nat := []
  /-- Several values were tried on the way here. -/
  chosen : Bool := false
  /-- This follows the starts, those of a refinement as well. -/
  opening : Bool := false
  /-- This is about what is proved of a start, and not about how the source picks it. -/
  reason : Bool := false
  /-- The cases on the way here, by number, each with what takes it back. -/
  asked : List (Nat × Move × (Cube → Cube)) := []
  /-- How many values each number of the arbitrary state has before any case. -/
  full : List (Nat × Option Nat) := []
  /-- The predicate that is proved here, if it is just one. -/
  duty : Option (Table × Nat) := none
  what : String := ""

/-- A split or question that nothing asked for where it stands. `undo` takes back what it added. -/
structure Owed where
  id : Nat
  undo : Cube → Cube

deriving instance BEq for Table

def codeOf : Table → Nat
  | .model => 0
  | .hint => 1
  | .steps => 2

/-- What a leaf leaves of the state. `fixed` are the cells with one value, as bits. `sizes` says how many values each cell
has if the questions of the source itself are not counted, and one more than `small` stands for any larger number.
`blocks` are the numbers of which it has a block. Everything is by the number of the cell, and never by its place in a list,
because a frame may have other cells open than the skeleton. -/
structure Rest_ where
  /-- The predicate that is proved here, if it is just one. -/
  duty : Option (Table × Nat)
  fixed : Nat
  sizes : List (Nat × Nat)
  blocks : List Nat
  deriving BEq

def Rest_.key (r : Rest_) : String := s!"{r.duty.map fun (tb, f) => (codeOf tb, f)} {r.fixed} {r.sizes} {r.blocks}"

/-- The most values of a small domain. The certificate writer splits a cell into so many cases by default. -/
def small : Nat := 16

structure Tally where
  reasons : Array String := #[]
  leaves : Nat := 0
  splits : Nat := 0
  asks : Nat := 0
  /-- Starts that were tried one by one. -/
  starts : Nat := 0
  /-- What the leaves leave of the cells, each kind once, with one of the places that have it. -/
  shut : Std.HashMap String (Rest_ × String) := {}
  /-- The cells of the state that were split or asked about, and those that a branch or guard of the source reads. -/
  used : List Nat := []
  read : List Nat := []
  /-- The cells that the source has read on the way here. -/
  path : List Nat := []
  /-- For a cell that a step changes, the cells that its new value or the way there depends on. -/
  flows : Std.HashMap Nat (List Nat) := {}
  owed : List Owed := []
  /-- The numbers of the cases that the source itself asks for. -/
  played : List Nat := []
  /-- Those that a guard or a branch of an action asks for. -/
  guarded : List Nat := []
  /-- The questions of the certificate alone, by number: the form, and the number below which it is cut. -/
  cuts : List (Nat × String × Int) := []
  /-- The leaves with a state in them. -/
  open_ : Nat := 0
  fresh : Nat := 0
  untraced : Nat := 0

abbrev Walk := ReaderT Place (StateRefT Tally IO)

def here : Walk Place := fun p => pure p

def lost {α} (what : String) : Walk α := do
  throw (.userError s!"{(← here).what}: cannot be replayed: {what}")

/-- Bounds that no further round makes closer. If there are none, nothing is said of the proof. -/
def boundsOf (c : Cube) : Walk (Array Span) := do
  let (spans, done) := spansIn c
  unless done do lost "the bounds of a case do not settle"
  return spans

def note (why : String) : Walk Unit := do
  let why := s!"{(← here).what}: {why}"
  modify fun t => if t.reasons.contains why then t else { t with reasons := t.reasons.push why }

/-- The cube with nothing known of cell `i`. -/
def blank (i : Nat) (c : Cube) : Cube :=
  ⟨c.doms.set i (match nth c.doms i with | some .int => .int | _ => .any),
    c.facts.map fun f => if f.ts.any (·.2 == i) then ⟨0, []⟩ else f⟩

def ofSource : Table → Bool
  | .model | .steps => true
  | .hint => false

def okay {α} : Sx α → Bool
  | .ok _ => true
  | _ => false

def wantOf {α} : Sx α → Option Want
  | .need w => some w
  | _ => none

def sameAtom (a b : Atom) : Bool := a.k == b.k && a.ts == b.ts

/-- The cube without what the answer to a question added. -/
def unasked (a : Atom) (c : Cube) : Cube :=
  ⟨c.doms, c.facts.map fun f => if sameAtom f a || sameAtom f a.neg then ⟨0, []⟩ else f⟩

/-- The cell whose value a cell is about: itself, or the one that a mark asks about. -/
def about (c : Cube) (i : Nat) : Nat := match nth c.doms i with
  | some (.mark j _) => j
  | _ => i

/-- The move decides just what is wanted. -/
def meets (c : Cube) (m : Move) (w : Option Want) : Bool := match m, w with
  | .split i, some (.split j) | .split i, some (.mark j _) => i == j || about c i == j
  | .ask a, some (.ask b) => sameAtom a b || sameAtom a b.neg
  | _, _ => false

/-- The proof looks at `c` here and needs `ok`. A case that this fails without has been of use. With `source` it is the
source that looks, at the cells that it cannot do without. -/
def look (source : Bool) (c : Cube) (ok : Cube → Bool) : Walk Unit := do
  let t ← get
  let cells := (← here).cells
  let owed := t.owed.filter fun o => ok (o.undo c)
  let more := if source then cells.filter fun i => !t.path.contains i && !ok (blank i c) else []
  modify fun t => { t with owed, read := (more ++ t.read).eraseDups, path := more ++ t.path }

/-- The evaluator runs here. A case that it would ask for itself if nobody had made it is one of the source, and not of
the certificate. It has to be the same comparison or cell: one that only entails the answer does not count. -/
def seek {α} (source : Bool) (c : Cube) (ev : Cube → Sx α) (guard : Bool := false) : Walk Unit := do
  look source c (okay ∘ ev)
  if source then
    let t ← get
    let more := (← here).asked.filterMap fun (id, m, undo) =>
      if (if guard then t.guarded else t.played).contains id then none else
      let c := undo c
      if meets c m (wantOf (ev c)) then some id else none
    unless more.isEmpty do modify fun t => { t with
      played := more ++ t.played, guarded := if guard then more ++ t.guarded else t.guarded }

/-- What the source reads and asks for in one branch, it does not in the next one. -/
def branch_ (go : Walk Unit) : Walk Unit := do
  let { path, played, guarded, .. } ← get
  go
  modify fun t => { t with path, played, guarded }

/-- The cube with what the hypotheses leave of each cell that they ask for, and whether they leave no more to do. So a cell
that is another name for one that is fixed is fixed as well. -/
partial def settle (T : Tables) (hyps : List Hyp) (c : Cube) (rounds : Nat := 256) : Cube × Bool := Id.run do
  let mut c := c
  let mut changed := false
  for h in hyps do
    match (sev (T h.table) c h.fuel h.env h.body).bind (Sv.truth c) with
    | .need (.split i) | .need (.mark i _) =>
      if let some ds := c.casesOf i then
        let left := ds.filter fun (_, d) => !h.refuted T d
        if left.length < ds.length then
          changed := true
          c := match nth c.doms i, left with
            | some (.mark ..), [(_, d)] => d
            | some (.fin _), _ => c.narrow i (left.map (·.1))
            | _, _ => c
    | .need (.ask a) =>
      if h.refuted T (c.know a) then
        c := c.know a.neg
        changed := true
      else if h.refuted T (c.know a.neg) then
        c := c.know a
        changed := true
    | _ => pure ()
  unless changed do return (c, true)
  if rounds == 0 then return (c, false)
  return settle T hyps c (rounds - 1)

/-- The same, or nothing is said of the proof. -/
def settledBy (T : Tables) (hyps : List Hyp) (c : Cube) : Walk Cube := do
  let (c, done) := settle T hyps c
  unless done do lost "the hypotheses of a case do not settle"
  return c

def leaf : Walk Unit := do
  modify fun t => { t with leaves := t.leaves + 1 }

/-- A form without its constant and its scale, and where the question cuts it: into the numbers up to there and the rest. -/
def cutOf (a : Atom) : Option (String × Int) :=
  let ts := (a.ts.foldl (init := ([] : List (Nat × Int))) fun ts (b, i) =>
    if ts.any (·.1 == i) then ts.map fun (j, c) => if i == j then (j, c + b) else (j, c) else (i, b) :: ts).filter (·.2 != 0)
  let ts := ts.mergeSort fun x y => x.1 ≤ y.1
  match ts with
  | [] => none
  | (_, b) :: _ =>
    let g : Int := (ts.foldl (fun (g : Nat) (_, c) => Nat.gcd g c.natAbs) 0 : Nat)
    let up := decide (0 < b)
    some (toString (ts.map fun (i, c) => (i, if up then c / g else -c / g)),
      if up then (-a.k).fdiv g else -((-a.k).fdiv g) - 1)

/-- The proof that something holds of a start. `goesThrough` judges its cases. -/
def proving {α} (go : Walk α) : Walk α := withReader (fun p => { p with reason := true }) go

/-- What is proved of a start goes through the starts if it takes a number, or a cell with more than two values, value by
value. It may look at a flag both ways if the rule that it proves asks for the flag there. `met` says whether it does. Only the
source may ask where a number is, while it picks the start, and then `asks` is true. No other case is allowed. -/
def goesThrough (asks : Bool) (x : Ctx) (m : Move) (met : Bool) : Walk Unit := do
  let p ← here
  match m with
  | .split i =>
    let before := p.asked.foldl (fun c (_, _, undo) => undo c) x.cube
    let j := about before i
    let many := match nth before.doms j with
      | some (.fin vs) => vs.length > 2 || vs.any (· matches .int _)
      | _ => true
    if many then note s!"what is proved of a start goes through the values of cell {j}"
    if !met then note "what is proved of a start splits a cell that it does not ask for"
  | .ask _ => if !asks then note "a start is cut where a number is, and the source does not ask for that there"
  | _ => return

/-- The cut is at the limit of a number of 64 bits. Every sum asks there whether it overflows. -/
def atLimit (z : Int) : Bool := z == 2 ^ 63 - 1 || z == -2 ^ 63 - 1

/-- How much of the state is left at the end of a branch. -/
def ended (x : Ctx) : Walk Unit := do
  leaf
  let p ← here
  let c ← settledBy p.T x.hyps x.cube
  let spans ← boundsOf c
  if empty c spans then return
  let { played, guarded, .. } ← get
  let cuts := p.asked.filterMap fun (id, m, _) => match m with
    -- At a start those of the source count as well. A chain of them can take a number value by value.
    | .ask a => if played.contains id && !p.opening then none else ((cutOf a).filter fun (_, z) => !atLimit z).map (id, ·)
    | _ => none
  modify fun t => { t with open_ := t.open_ + 1, cuts := cuts.filter (!t.cuts.contains ·) ++ t.cuts }
  -- What a step or a start picks is a number like any other.
  let picked := (List.range x.cube.doms.length).filter fun i => i ≥ p.root.doms.length && isCount x.cube i
  unless picked.isEmpty && p.cells.isEmpty do
    let shut := p.cells.filter (fixed c spans)
    -- A number that is split into its values was not asked for, even if the evaluator then reads the value.
    let given := p.asked.filter fun (id, m, _) => match m with
      | .split i => guarded.contains id && !isCount p.root (about x.cube i)
      | _ => played.contains id
    let own ← if given.isEmpty then pure c
      else settledBy p.T x.hyps (given.foldl (fun c (_, _, undo) => undo c) x.cube)
    let ownSpans ← boundsOf own
    unless picked.isEmpty do
      let all ← settledBy p.T x.hyps (p.asked.foldl (fun c (_, _, undo) => undo c) x.cube)
      let allSpans ← boundsOf all
      for i in picked do
        let (n, k) := (widthOf all allSpans i, widthOf own ownSpans i)
        if n != k && isBlock n k then note "a number that the source picks is taken a few values at a time"
    let blocks := p.cells.filter fun i => isCount p.root i && isBlock ((p.full.lookup i).getD none) (widthOf own ownSpans i)
    let rest : Rest_ := ⟨p.duty, shut.foldl (fun b i => b ||| (1 <<< i)) 0,
      p.cells.map fun i => (i, sizeOf_ own ownSpans small i), blocks⟩
    unless p.cells.isEmpty do modify fun t => { t with shut := t.shut.insertIfNew rest.key (rest, p.what) }

/-- The cases of a move. `want` is what the evaluator asked for at this place, and `source` whether it ran the source. -/
def cases {α} (x : Ctx) (m : Move) (want : Option Want) (source : Bool) (kids : List α) (go : Ctx → α → Walk Unit) :
    Walk Unit := do
  let p ← here
  let n := p.root.doms.length
  let met := meets x.cube m want
  let undo : Option (Cube → Cube) ← match m with
    | .split i => do
      let j := about x.cube i
      modify fun t => { t with splits := t.splits + 1
                               used := if j < n && !t.used.contains j then j :: t.used else t.used
                               read := if met && source && j < n && !t.read.contains j then j :: t.read else t.read
                               path := if met && source && j < n && !t.path.contains j then j :: t.path else t.path }
      pure (some fun c => { c with doms := ((c.doms.set i ((nth x.cube.doms i).getD .any)).set j
        ((nth x.cube.doms j).getD .any)) })
    | .ask a => do
      let js := (a.ts.map (·.2)).filter (· < n)
      let _ ← boundsOf x.cube
      if packed p.root a || packed x.cube a then note "a question about a packed form"
      modify fun t => { t with asks := t.asks + 1
                               used := (js ++ t.used).eraseDups
                               read := if met && source then (js ++ t.read).eraseDups else t.read
                               path := if met && source then (js ++ t.path).eraseDups else t.path }
      pure (some (unasked a))
    | .pin .. => do note "an integer taken value by value (Move.pin)"; pure none
    | .vacuous i => do
      if let some h := nth x.hyps i then look (ofSource h.table) x.cube fun c => h.refuted p.T c
      pure none
    | .absurd ws => do look false x.cube fun c => c.refutes ws; pure none
    | .part i j => do
      if let some h := nth x.hyps i then look (ofSource h.table) x.cube fun c => (h.part p.T c j).isSome
      pure none
  let some ys := m.open p.T x | lost "a move does not open"
  if ys.length != kids.length then lost "another number of cases"
  -- No state gets into a branch that contradicts itself.
  if ys.isEmpty then return ← leaf
  if p.reason then goesThrough false x m met
  let id := (← get).fresh
  match met, undo with
  | false, some undo => modify fun t => { t with fresh := id + 1, owed := ⟨id, undo⟩ :: t.owed }
  | _, _ => modify fun t => { t with fresh := id + 1 }
  let asked := match undo with
    | some undo => [(id, m, undo)]
    | none => []
  if met && source then modify fun t => { t with played := id :: t.played }
  let mut taken := 0
  for (y, kid) in ys.zip kids do
    let before := (← get).open_
    branch_ (withReader (fun p => { p with chosen := p.chosen || ys.length > 1, asked := asked ++ p.asked }) (go y kid))
    if (← get).open_ > before then taken := taken + 1
  -- A question with one answer cuts nothing.
  if taken < 2 then modify fun t => { t with cuts := t.cuts.filter (·.1 != id) }
  let idle := !met && undo.isSome && (← get).owed.any (·.id == id)
  if idle then
    modify fun t => { t with owed := t.owed.filter (·.id != id), untraced := t.untraced + 1 }
    match m with
    | .split i => note s!"a split of cell {about x.cube i} that nothing below it needs"
    | _ => note "a question that nothing below it needs"

/-- A tree of cases with `ev` at its leaves. -/
partial def tree {α β} (x : Ctx) (ev : Cube → Sx β) (source : Bool) (t : Case α) (go : Ctx → α → Walk Unit) :
    Walk Unit :=
  match t with
  | .leaf a => go x a
  | .move m kids => cases x m (wantOf (ev x.cube)) source kids fun y t => tree y ev source t go

/-- What happens inside a reason adds the leaves that its cases add. -/
def inner (go : Walk Unit) : Walk Unit := do
  go
  modify fun t => { t with leaves := t.leaves - 1 }

partial def total (tb : Table) (x : Ctx) (n : Nat) (env : List Sv) (e : Core) (t : Total) : Walk Unit := do
  let p ← here
  let src := ofSource tb
  let ev := fun (m : Nat) (env : List Sv) (e : Core) (c : Cube) => sev (p.T tb) c m env e
  match t with
  | .leaf => seek src x.cube (ev n env e); ended x
  | .move m kids => cases x m (wantOf (ev n env e x.cube)) src kids fun y t => total tb y n env e t
  | t =>
    let m + 1 := n | lost "fuel"
    match t, e with
    | .flip a, .op .not [e] => total tb x m env e a
    | .cond i yes no, .ite c a b =>
      inner (total tb x m env c i)
      total tb (x.assume ⟨tb, m, env, c, true⟩) m env a yes
      total tb (x.assume ⟨tb, m, env, c, false⟩) m env b no
      modify fun t => { t with leaves := t.leaves - 1 }
    | .know r i kept, .ite c a b =>
      inner (total tb x m env c i)
      total tb (x.assume ⟨tb, m, env, c, r⟩) m env (branch r a b) kept
    | .each ts, .all d b | .each ts, .exists_ d b =>
      seek src x.cube fun c => sElements c (ev m env d c)
      let .ok ss := sElements x.cube (ev m env d x.cube) | lost "a domain"
      if ss.length != ts.length then lost "another number of elements"
      for (s, t) in ss.zip ts do inner (total tb x m (s :: env) b t)
      leaf
    | .let_ t, .let_ a b =>
      seek src x.cube (ev m env a)
      let .ok s := ev m env a x.cube | lost "a binding"
      total tb x m (s :: env) b t
    | .call t, .call f args =>
      seek src x.cube fun c => sEvals (fun a => ev m env a c) args
      let (.ok ss, some b) := (sEvals (fun a => ev m env a x.cube) args, nth (p.T tb).funcs f) | lost "a call"
      total tb x m (sFrame ss []) b t
    | .match_ t, .match_ e arms =>
      seek src x.cube (ev m env e)
      let .ok s := ev m env e x.cube | lost "a scrutinee"
      seek src x.cube fun c => sSelect c (sev (p.T tb) c m) s env arms
      let .ok (some (env', b)) := sSelect x.cube (sev (p.T tb) x.cube m) s env arms | lost "an arm"
      total tb x m env' b t
    | _, _ => lost "another shape"

/-- Why a predicate has a value on a term. -/
def why (x : Ctx) (tb : Table) (f : Nat) (b : Bool) (s : Sv) (w : Why) : Walk Unit :=
  withReader (fun p => { p with duty := if b then some (tb, f) else none }) do
  let p ← here
  let ev := fun (c : Cube) => (sev (p.T tb) c budget [s] (.call f [.var 0])).bind (Sv.truth c)
  match w with
  | .case t => inner (tree x ev (ofSource tb) t fun y _ => do look (ofSource tb) y.cube (okay ∘ ev); ended y)
  | .parts t => inner (total tb x budget [s] (.call f [.var 0]) t)
  | w => look false x.cube fun c => w.check p.T p.frames { x with cube := c } tb f b s

def whys (x : Ctx) (s : Sv) (fs : List (Table × Nat)) (ws : List Why) : Walk Unit := do
  if fs.length != ws.length then lost "another number of reasons"
  for ((tb, f), w) in fs.zip ws do why x tb f true s w

def inside (c : Context) (x : Ctx) (s : Sv) (t : Case Unit) : Walk Unit := do
  if c.base.bounded then
    let ev := fun (d : Cube) => sWithin c.base.prog.defs d typeDepth c.base.state s
    inner (tree x ev false t fun y _ => do seek false y.cube ev; ended y)

/-- The constraints before the first that is false, and that one. -/
def outside (x : Ctx) (s : Sv) (last : Why) : List Nat → List Why → Walk Unit
  | f :: fs, w :: ws => do why x .model f true s w; outside x s last fs ws
  | f :: _, [] => why x .model f false s last
  | [], _ => lost "another number of constraints"

def stepIsAt (x : Ctx) (a s : Sv) (k : Constraint) (t : Total) : Walk Unit :=
  inner (total .model x budget [a, s] (.call k.pred [.var 0, .var 1]) t)

def barredAt (x : Ctx) (a s : Sv) (last : Total) : List Constraint → List Total → Walk Unit
  | k :: ks, t :: ts => do stepIsAt x a s k t; barredAt x a s last ks ts
  | k :: _, [] => stepIsAt x a s k last
  | [], _ => lost "another number of step constraints"

/-- The parts of `s` that stand where `p` has its cells. -/
partial def refit (c : Cube) (σ : Array Sv) (p s : Sv) : Array Sv :=
  let bit := fun (σ : Array Sv) (g h : Bit) => match g, h with
    | .cell i, .cell j => σ.setIfInBounds i (.cell j)
    | .cell i, .lit b => σ.setIfInBounds i (.val (.bool b))
    | _, _ => σ
  match p, s with
  | .cell i, s => σ.setIfInBounds i s
  | .pick gs xs, .pick hs ys => if gs.length == hs.length && xs.length == ys.length then
      (xs.zip ys).foldl (fun σ (x, y) => refit c σ x y) ((gs.zip hs).foldl (fun σ (g, h) => bit σ g h) σ) else σ
  | .con _ as, s => match s.fields c with
    | some (_, ss) => (as.zip ss).foldl (fun σ (x, y) => refit c σ x y) σ
    | none => σ
  | .list xs, s => match s.elems c with
    | some ss => (xs.zip ss).foldl (fun σ (x, y) => refit c σ x y) σ
    | none => σ
  | _, _ => σ

/-- The state is one of the pattern, with the cells of the certificate or with those that can be read off it. So a
certificate gives no reason for a split by the cells that it writes down. -/
def lands_ (c : Cube) (cells : List Sv) (cube : Cube) (shape s : Sv) : Bool :=
  let ok := fun σ => c.seats σ cube && c.fits σ shape s
  ok cells || ok (refit c cells.toArray shape s).toList

/-- What the cells of the new state are made of. -/
def flowing (h : Hint) (x : Ctx) (cells : List Sv) (s : Sv) : Walk Unit := do
  let p ← here
  if p.cells.isEmpty then return
  let n := p.root.doms.length
  let σ := refit x.cube cells.toArray h.shape s
  let path := (← get).path
  for k in p.cells do
    let some t := σ[k]? | continue
    unless x.cube.equal t (.cell k) do
      let from_ := path ++ ((cellsIn t).map (about x.cube)).filter (· < n)
      modify fun t => { t with flows := t.flows.insert k (from_ ++ (t.flows.getD k [])).eraseDups }

/-- Where a state goes. `from_` is the source under step constraints. -/
def landing (c : Context) (h : Hint) (from_ : Option Sv) (x : Ctx) (s : Sv) (l : Land) : Walk Unit := do
  let keep := fun ls cells ps => do
    flowing h x cells s
    whys x s (limits c) ls
    look false x.cube fun d => lands_ d cells h.cube h.shape s
    whys x s h.preds (ps.map (Why.full cells))
  let harmless := fun range invs => do inside c x s range; whys x s (native c.base.invariants) invs
  match from_, l with
  | none, .keep ls cells ps => keep ls cells ps
  -- The kernel looks once at what the reasons share. Here each reason is taken in full, as in `keep`.
  | none, .rest ls cells _ ps => keep ls cells ps
  | _, .drop before last range invs => outside x s last (c.filters.map (·.pred)) before; harmless range invs
  | some a, .cross ls ts cells ps =>
    keep ls cells ps
    if c.steps.length != ts.length then lost "another number of step constraints"
    for (k, t) in c.steps.zip ts do stepIsAt x a s k t
  | some a, .bar ls before last range invs =>
    whys x s (limits c) ls
    barredAt x a s last c.steps before
    harmless range invs
  | _, _ => lost "another landing"
  ended x

/-- What the next expression of an action asks for. -/
def wants (T : Tables) (c : Cube) (n : Nat) (env : List Sv) (a : Act) : Option Want :=
  let ev := sev (T .model) c (n - 1) env
  match a with
  | .ret e | .let_ e _ => wantOf (ev e)
  | .require e _ | .ite e _ _ => wantOf ((ev e).bind (Sv.truth c))
  | .any d _ => wantOf (sElements c (ev d))
  | .call _ args => wantOf (sEvals ev args)
  | .match_ _ e arms => match ev e with
    | .ok v => wantOf (sSelect c (sev (T .model) c (n - 1)) v env arms)
    | r => wantOf r
  | _ => none

/-! ## Integer keys as action names

A small source grammar. The local at position i selects a participant, the next local is
the state. The selected map entry controls the action and is updated in every result.
No value expression may use the index except to address a map of those participants. -/
namespace Dispatch

/-- A field with one distinct open cell per key, in the order of the source domain. -/
def slots (cells : List Nat) (keys : List Int) (field : Sv) : Bool := Id.run do
  let .list entries := field | return false
  if entries.length != keys.length then return false
  let mut seen := []
  for entry in entries, key in keys do
    let .con 0 [.val (.int k), .cell j] := entry | return false
    unless k == key && cells.contains j && !seen.contains j do return false
    seen := j :: seen
  return true

def fieldOf (maps : List Nat) (i : Nat) : Core → Option Nat
  | .op (.proj f) [.var j] => if j == i + 1 && maps.contains f then some f else none
  | _ => none

/-- A neighbour address may use arithmetic on the index and constants. No lookup or branch. -/
partial def address (i : Nat) : Core → Bool
  | .var j => j == i
  | .lit (.int _) => true
  | .op (.arith _ _ _) args => args.all (address i)
  | _ => false

def key (q : Prog) (i : Nat) : Core → Bool
  | .call f [.var j] => i == j && (nth q.funcs f).any (address 0)
  | e => address i e

partial def value (q : Prog) (maps : List Nat) (i : Nat) : Core → Bool
  | .var j => i != j
  | .lit _ => true
  | .op .get [m, k] => (fieldOf maps i m).isSome && key q i k
  | .op _ args | .con _ args => args.all (value q maps i)
  | .ite c a b => [c, a, b].all (value q maps i)
  | _ => false

def selected (maps : List Nat) (i : Nat) : Core → Option Nat
  | .op .get [m, .var j] => if i == j then fieldOf maps i m else none
  | _ => none

/-- Inspect all arms, including those disabled in the current cube. A nested choice
shifts the two locals. Only calls forwarding the pair unchanged can introduce a new frame. -/
def body (q : Prog) (maps : List Nat) : Nat → Nat → Option Nat → Act → Bool
  | 0, _, _, _ => false
  | n + 1, i, guard, a =>
    let go := body q maps n
    let safe := value q maps i
    match a with
    | .arms as => !as.isEmpty && as.all (go i guard)
    | .call f [.var s, .var j] =>
      s == i + 1 && j == i && (nth q.acts f).any (go 0 guard)
    | .require e b =>
      let slot := match e with
        | .op .eq [r, .lit _] | .op .ne [r, .lit _] => selected maps i r
        | _ => none
      safe e && go i (guard.orElse fun _ => slot) b
    | .match_ _ e arms =>
      let slot := selected maps i e
      slot.isSome && !arms.isEmpty && arms.all fun
        | (.con _ [], none, b) => go i slot b
        | _ => false
    | .any d b => safe d && go (i + 1) guard b
    | .ret (.con _ fields) => guard.any fun f =>
      f < fields.length && fields.zipIdx.all fun (e, k) => match e with
        | .op .put [m, .var j, v] => j == i && fieldOf maps i m == some k && safe v
        | _ => k != f && safe e
    | _ => false

def accepts (p : Place) (env : List Sv) (d : Core) (a : Act) : Bool := Id.run do
  if p.opening || p.cells.isEmpty then return false
  let [.con _ fields] := env | return false
  let .lit (.list vs) := d | return false
  let some keys := Grammar.intsOf vs | return false
  let first :: _ := keys | return false
  unless keys.zipIdx.all (fun (k, i) => k == first + i) do return false
  let maps := fields.zipIdx.filterMap fun (v, i) => if slots p.cells keys v then some i else none
  return !maps.isEmpty && body (p.T .model) maps 32 0 none a

end Dispatch

/-- The elements of the kind are integers. -/
def _root_.F0.V11.Sym.Fam.number (f : Fam) : Bool := match f.term with
  | .val (.int _) | .lin .. => true
  | .cell i => match nth f.cube.doms i with
    | some (.fin vs) => vs.any (· matches .int _)
    | some .int => true
    | _ => false
  | _ => false

/-- What fills the holes at this level, and what fills those of that. -/
inductive Fill (δ : Type) where
  | none
  | parts (ts : List (Cert δ))
  | groups (us : Subs δ)

variable {δ : Type}

partial def action (goal : Ctx → Sv → δ → Walk Unit) (fills : Fill δ) (x : Ctx) (s : Stack) (n : Nat) (env : List Sv)
    (a : Act) (t : Cert δ) : Walk Unit := do
  let p ← here
  let T := p.T
  let go := action goal fills
  match t with
  | .move m kids =>
    let want := wants T x.cube n env a
    -- The source may ask where a number is while it picks the start. `Tally.cuts` counts that as well.
    if p.opening then
      let met := meets x.cube m want
      goesThrough met x m met
    cases x m want true kids fun y t => go y s n env a t
  | .hole i => match fills with
    | .none => lost "a hole"
    | .parts ts => match nth ts i with
      | some t => action goal .none x s n env a t
      | _ => lost "a hole"
    | .groups us => match nth us i with
      | some (t, ts) => action goal (.parts ts) x s n env a t
      | _ => lost "a hole"
  | t =>
    let m + 1 := n | lost "fuel"
    let ev := fun (e : Core) (c : Cube) => sev (T .model) c m env e
    let truth := fun (e : Core) (c : Cube) => (ev e c).bind (Sv.truth c)
    match a with
    | .ret e =>
      seek true x.cube (ev e) (guard := true)
      let .ok v := ev e x.cube | lost "a result"
      match s with
      | [] => match t with
        | .done d => goal x v d
        | _ => lost "no end"
      | (k, env', b) :: s => go x s k (v :: env') b t
    | .require e b => match t with
      | .guard g kid =>
        let y := x.assume ⟨.model, m, env, e, true⟩
        let proof := inner (total .model x m env e g)
        if p.opening then proving proof else proof
        go y s m env b kid
      | t =>
        seek true x.cube (truth e) (guard := true)
        match truth e x.cube with
        | .ok true => go x s m env b t
        -- No step is taken here, so there is nothing to prove of this branch.
        | .ok false => leaf
        | _ => lost "a guard"
    | .let_ e b =>
      seek true x.cube (ev e) (guard := true)
      let .ok v := ev e x.cube | lost "a binding"
      go x s m (v :: env) b t
    | .ite e b d =>
      seek true x.cube (truth e) (guard := true)
      match truth e x.cube with
      | .ok true => go x s m env b t
      | .ok false => go x s m env d t
      | _ => lost "a condition"
    | .any d b =>
      let wide := fun (many : Bool) (go : Walk Unit) => withReader (fun p => { p with chosen := p.chosen || many }) go
      match t with
      | .fresh kid =>
        look true x.cube fun c => match ev d c with | .ok r => (values c r).isSome | _ => false
        let .ok r := ev d x.cube | lost "a domain"
        let some vs := values x.cube r | lost "a domain"
        go (x.add [.fin vs]) s m (.cell x.cube.doms.length :: env) b kid
      | .maps kid => match m, d with
        | k + 1, .op .maps args =>
          let .ok [ks, vs] := sEvals (sev (T .model) x.cube k env) args | lost "a domain"
          let (some ks, some vs) := (values x.cube ks, values x.cube vs) | lost "a domain"
          go (x.add (ks.map fun _ => .fin vs)) s m (.list (entries x.cube.doms.length ks) :: env) b kid
        | _, _ => lost "a domain"
      | .cover kids =>
        let some k := cover (T .model) deep x.cube [] m env d | lost "a domain"
        if k.fams.length != kids.length then lost "another number of kinds"
        -- The kinds are tried one by one, as the elements in `any`, whether they have one value each or a few.
        if k.fams.length > 2 && k.fams.any Fam.number then note "the numbers that the source picks from are tried one by one"
        if p.opening && k.fams.length > 1 then note "the kinds of element that a start picks from are tried one by one"
        for (f, t) in k.fams.zip kids do
          branch_ (wide (k.fams.length > 1) (go ⟨f.cube, []⟩ s m (f.term :: env) b t))
      | .any kids =>
        seek true x.cube (fun c => sElements c (ev d c)) (guard := true)
        let .ok ss := sElements x.cube (ev d x.cube) | lost "a domain"
        if ss.length != kids.length then lost "another number of elements"
        if ss.length > 2 && ss.any (· matches .val (.int _)) && !Dispatch.accepts p env d b then
          note "the numbers that the source picks from are tried one by one"
        if p.opening && ss.length > 1 then note "the values that a start picks from are tried one by one"
        for (e, t) in ss.zip kids do branch_ (wide (ss.length > 1) (go x s m (e :: env) b t))
      | _ => lost "no domain"
    | .arms as => match t with
      | .arms kids =>
        if as.length != kids.length then lost "another number of arms"
        for (a, t) in as.zip kids do branch_ (go x s m env a t)
      | _ => lost "no arms"
    | .call f args =>
      seek true x.cube (fun c => sEvals (sev (T .model) c m env) args) (guard := true)
      let (.ok vs, some b) := (sEvals (sev (T .model) x.cube m env) args, nth (T .model).acts f) | lost "a call"
      go x s m (sFrame vs []) b t
    | .bind a b => go x ((m, env, b) :: s) m env a t
    | .match_ part e arms =>
      seek true x.cube (ev e) (guard := true)
      let .ok v := ev e x.cube | lost "a scrutinee"
      seek true x.cube (fun c => sSelect c (sev (T .model) c m) v env arms) (guard := true)
      match sSelect x.cube (sev (T .model) x.cube m) v env arms with
      | .ok (some (env', b)) => go x s m env' b t
      | .ok none => if part then leaf else lost "no arm"
      | _ => lost "an arm"
    | .unused => lost "unused"

/-! ## Predicates -/

/-- What asking a predicate for its value on the state of the hint takes: how many answers, how many of the cells
an answer can fix, and the reasons against it. -/
structure Asked where
  leaves : Nat := 0
  most : Nat := 0
  mostFalse : Nat := 0
  reasons : Array String := #[]

def Asked.add (a : Asked) (why : String) : Asked :=
  if a.reasons.contains why then a else { a with reasons := a.reasons.push why }

partial def asking (T : Tables) (tb : Table) (f : Nat) (shape : Sv) (cells : List Nat) (limit : Nat) (c : Cube) (a : Asked)
    (depth : Nat := 0) : Asked :=
  if a.leaves ≥ limit then a.add "too many cases" else
  let two := fun (cs : List Cube) (a : Asked) => cs.foldl (fun a c => asking T tb f shape cells limit c a (depth + 1)) a
  match (sev (T tb) c budget [shape] (.call f [.var 0])).bind (Sv.truth c) with
  | .fault => { a with leaves := a.leaves + 1 }
  | .ok b =>
    let spans := spansOf c
    let n := (cells.filter (fixed c spans)).length
    let a := { a with leaves := a.leaves + 1, most := max a.most n,
                      mostFalse := if b then a.mostFalse else max a.mostFalse n }
    if n == cells.length && cells.length ≥ 2 && depth ≥ 2 then
      a.add (if b then "a list of states" else "excludes one state") else a
  | .need (.split i) | .need (.mark i _) => match c.casesOf i with
    | some ds => two (ds.map (·.2)) a
    | none => a.add "an unknown encoding"
  | .need (.ask q) =>
    let a := if packed c q then a.add "a packed form" else a
    two ([c.know q, c.know q.neg].filter fun d => !empty d (spansOf d)) a
  | .need _ => a.add "an unknown encoding"

/-! ## What a duty depends on -/

mutual
partial def shiftBit (n : Nat) : Bit → Bit
  | .cell i => .cell (i + n)
  | .any is => .any (is.map (· + n))
  | b => b
partial def shift (n : Nat) : Sv → Sv
  | .cell i => .cell (i + n)
  | .con t as => .con t (as.map (shift n))
  | .list xs => .list (xs.map (shift n))
  | .lin k ts => .lin k (ts.map fun (a, i) => (a, i + n))
  | .pick gs xs => .pick (gs.map (shiftBit n)) (xs.map (shift n))
  | s => s
end

/-- Two arbitrary states of the skeleton. -/
def twice (c : Cube) : Cube :=
  let n := c.doms.length
  ⟨c.doms ++ c.doms.map (fun | .mark j vs => .mark (j + n) vs | d => d),
    c.facts ++ c.facts.map fun f => ⟨f.k, f.ts.map fun (a, i) => (a, i + n)⟩⟩

/-- The skeleton without what the certificate says of its numbers. That may entail the claim, and then the claim would
seem to depend on nothing. -/
def bare (c : Cube) : Cube :=
  ⟨c.doms.map fun | .fin vs => if vs.any (· matches .int _) then .int else .fin vs | d => d, []⟩

/-- The cells that a value depends on, over all of its cases. -/
partial def reading (ev : Cube → Sr) (c : Cube) (seen : List Nat × Nat) : Option (List Nat × Nat) :=
  let (seen, left) := seen
  if left == 0 then none else
  let over := fun (js : List Nat) (cs : List Cube) =>
    cs.foldlM (fun s c => reading ev c s) ((js.map (about c) ++ seen).eraseDups, left - 1)
  match ev c with
  | .ok s => some (((openCells c s).map (about c) ++ seen).eraseDups, left - 1)
  | .fault => some (seen, left - 1)
  | .need (.split i) | .need (.mark i _) => (c.casesOf i).bind fun ds => over [i] (ds.map (·.2))
  | .need (.ask a) => over (a.ts.map (·.2)) [c.know a, c.know a.neg]
  | .need _ => none

/-- What a duty is about: the claim or a predicate of the hint, and which function of which table, if it is just one. -/
structure Name_ where
  name : String
  is : Option (Table × Nat) := none
  deriving BEq

/-- One duty: a conjunct of the claim or of a predicate, with the conditions under which it is asked for. -/
abbrev Duty := List (List Sv × Nat × Core)

/-- The conjuncts of a predicate, each instance of a quantifier on its own. A promise about one part of the state does
not hide what is done with another part. -/
partial def duties_ (p : Prog) (c : Cube) (env : List Sv) (n : Nat) (e : Core) : List Duty :=
  let whole := [[(env, n, e)]]
  let n' := n - 1
  if n == 0 then whole else
  let ev := sev p c n' env
  match e with
  | .ite a b (.lit (.bool false)) => duties_ p c env n' a ++ duties_ p c env n' b
  | .ite a (.lit (.bool false)) b => [(env, n', a)] :: duties_ p c env n' b
  | .ite a b (.lit (.bool true)) => (duties_ p c env n' b).map ((env, n', a) :: ·)
  | .let_ a b => match ev a with
    | .ok s => duties_ p c (s :: env) n' b
    | _ => whole
  | .call f as => match sEvals ev as, nth p.funcs f with
    | .ok ss, some b => duties_ p c (sFrame ss []) n' b
    | _, _ => whole
  | .all d b => match sElements c (ev d) with
    | .ok ss => ss.flatMap fun s => duties_ p c (s :: env) n' b
    | _ => whole
  -- The image of a state, field by field.
  | .con _ as => as.flatMap (duties_ p c env n')
  | _ => whole

/-- For each duty of a predicate the cells that it reads. -/
def reads (p : Prog) (c : Cube) (env : List Sv) (f : Nat) (args : List Core) : Option (List (List Nat)) :=
  (duties_ p c env budget (.call f args)).mapM fun d => do
    let (is, _) ← d.foldlM (fun s (env, n, e) => reading (fun c => sev p c n env e) c s) (([], 20000) : List Nat × Nat)
    pure is

/-! ## The hint -/

/-- What keeps the form of a hint from being general: what the grammar does not know, and predicates that fix all that they depend on.
`slices` says what each predicate depends on. -/
def hintReasons (source : Prog) (T : Tables) (h : Hint) (slices : List (Name_ × List Nat)) : List String × List String :=
  Id.run do
  let room := h.room
  let mut listed := #[]
  for ((tb, f), i) in h.preds.zipIdx do
    let slice := ((slices.filter (·.1.name == s!"predicate {i}")).flatMap (·.2)).eraseDups
    for why in (asking T tb f h.shape slice 4000 room {}).reasons do listed := listed.push s!"predicate {i}: {why}"
  let preds := h.preds.zipIdx.map fun ((tb, f), i) => (s!"predicate {i}", T tb, f)
  return (Grammar.outside source h.shape h.cube (h.quots.map (·.2)) preds, listed.toList)

end F0.V11.Sym.General

namespace F0.V11.Sym.General
open SourceSem (Res Gap)

/-- A place in the proof about an arbitrary state, with the width of each of its numbers. The hypotheses hold before any
case, so what they leave of a number is no work of the certificate. -/
def Place.arbitrary (p : Place) (hyps : List Hyp := []) : IO Place := do
  let (c, done) := settle p.T hyps p.root
  let (spans, near) := spansIn c
  unless done && near do throw (.userError s!"{p.what}: the bounds of its cells do not settle")
  return { p with full := p.cells.map fun i => (i, widthOf c spans i) }

/-- One frame. It has cells of its own, unless its pattern is the skeleton. Then it is held against the open cells of the
skeleton and their widths there, whatever its own cube says of them. A frame may leave out what bounds a number. -/
def deciding (T : Tables) (h : Hint) (skeleton : Place) (f : Frame) (what : String) (start : Bool := false) :
    IO (Tally × Bool × Place) := do
  let src := ofSource f.table
  let ev := fun (c : Cube) => match sev (T f.table) c budget [f.pat] (.call f.f [.var 0]) with
    | .ok s => if (s.known c).isSome then .ok () else (.need .stuck : Sx Unit)
    | .fault => .ok ()
    | .need w => .need w
  -- The same term, cell for cell, once each cell has a value of its own.
  let name := fun (i : Nat) => V.con i []
  let names : Cube := ⟨(List.range (max f.doms.length h.cube.doms.length)).map fun i => .fin [name i], []⟩
  let same := names.equal f.pat h.shape
  let place ← if same then pure { skeleton with frames := [], root := f.cube, what }
    else ({ T, root := f.cube, cells := openCells f.cube f.pat, what } : Place).arbitrary
  -- A frame of the starts is a part of what is proved of them.
  let place := if start then { place with opening := true, reason := true } else place
  let ((), t) ← ((tree ⟨f.cube, []⟩ ev src f.tree fun y _ => do seek src y.cube ev; ended y).run place).run {}
  return (t, same, place)

/-- An arbitrary state of the invariant. -/
def skeletonOf (c : Context) (h : Hint) (frames : List Frame) : IO Place :=
  ({ T := tables c.base.prog h, frames, root := h.room, cells := openCells h.room h.shape, what := "the skeleton" }
    : Place).arbitrary (source c h).hyps

/-- No more than a few states are left of this one. -/
def few (c : Cube) (s : Sv) : Bool :=
  let spans := spansOf c
  decide (((openCells c s).foldl (fun n i => min (n * sizeOf_ c spans small i) (small + 1)) 1) ≤ small)

def starting (c : Context) (h : Hint) (i : Nat) (cert : Cert Landing) (subs : Subs Landing) : Walk Unit := do
  action (fun x s t => proving (tree x (fun _ => (.ok () : Sx Unit)) true t fun y l => do
      landing c h none y s l
      let _ ← boundsOf y.cube
      if (← here).chosen && few y.cube s then modify fun t => { t with starts := t.starts + 1 }))
    (.groups subs) nothing [] budget [] (.call i []) cert

def stepping (c : Context) (h : Hint) (t : StepCert) : Walk Unit := do
  let x := source c h
  let none_ := fun (_ : Cube) => (.ok () : Sx Unit)
  if c.steps.isEmpty then
    action (fun x s t => tree x none_ true t fun y l => landing c h none y s l) (.groups t.subs) x [] (stepFuel c)
      [h.shape] (stepAct c) t.run
  else
    action (fun x p t => do
        let some (_, [a, s]) := p.fields x.cube | lost "a step is no pair"
        tree x none_ true t fun y l => landing c h (some a) y s l)
      (.groups t.subs) x [] (stepFuel c) [h.shape] (stepAct c) t.run

/-- The first question along the deterministic prefix of next. Stop before any choice of
witness: which witness the certificate supplies must not determine which cut we forgive. -/
def liveWant (T : Tables) (c : Cube) : Nat → List Sv → Act → Option Want
  | 0, _, _ => none
  | n + 1, env, a => Id.run do
    let ev := sev (T .model) c n env
    match a with
    | .call f args =>
      if let .ok vs := sEvals ev args then
        if let some body := nth (T .model).acts f then return liveWant T c n (sFrame vs []) body
    | .require e body =>
      if let .ok true := (ev e).bind (Sv.truth c) then return liveWant T c n env body
    | .ite e yes no =>
      if let .ok b := (ev e).bind (Sv.truth c) then return liveWant T c n env (if b then yes else no)
    | .let_ e body =>
      if let .ok v := ev e then return liveWant T c n (v :: env) body
    | .ret _ => pure ()
    | _ => return none
    return wants T c (n + 1) env a

/-- The move can enclose the live duty itself. Credit only a lone comparison, never
a sequence of questions or a split that merely implies the answer. -/
def creditLive (next : Nat) (s : Sv) (c : Cube) : Walk Unit := do
  let p ← here
  let [(id, .ask a, undo)] := p.asked | return
  let before := undo c
  if meets before (.ask a) (liveWant p.T before budget [s] (.call next [.var 0])) then
    modify fun t => { t with played := id :: t.played }

def owning (c : Context) (h : Hint) (t : StepCert) : Walk Unit := do
  let p ← here
  let none_ := fun (_ : Cube) => (.ok () : Sx Unit)
  action (fun x s t => do
      let some (i, [s]) := s.fields x.cube | lost "a duty is no pair"
      tree x none_ true t fun y o => do
        match i, o with
        | 0, .range t => inside c y s t
        | 1, .live t =>
          if c.base.deadlock then
            inner (tree y none_ true t fun y l => do
              look true y.cube fun d => alive c h p.frames s { y with cube := d } l
              match l with
              | .terminal w => match c.base.terminal with
                | some f => why y .model f true s w
                | none => lost "no terminal"
              | .pick _ => creditLive c.base.next s y.cube
              ended y)
        | i + 2, .inv w =>
          let some f := nth c.base.invariants i | lost "no such invariant"
          why y .model f true s w
        | _, _ => lost "another duty"
        ended y)
    (.groups t.ownSubs) (source c h) [] budget [h.shape] (duties c) t.own

def run (p : Place) (w : Walk Unit) : IO Tally := do
  let ((), t) ← (w.run p).run {}
  return t

end F0.V11.Sym.General

namespace F0.V11.Sym.General
open SourceSem (Res Gap)

/-! ## Step properties and refinements -/

def edging (c : Context) (h : Hint) (ks : List StepProperty) (t : EdgeCert) : Walk Unit := do
  action (fun x s t => do
      let some (_, [a, b]) := s.fields x.cube | lost "a step is no pair"
      tree x (fun _ => (.ok () : Sx Unit)) true t fun y k => do
        match k with
        | .same => look true y.cube fun d => d.equal a b
        | .all ts =>
          if ks.length != ts.length then lost "another number of properties"
          for (k, t) in ks.zip ts do inner (total .steps y budget [a, b] (.call k.pred [.var 0, .var 1]) t)
        ended y)
    (.groups t.subs) (source c h) [] (budget + 1) [h.shape] (paired c.base.next) t.run

/-- The two images of a step, as `two` makes them. -/
partial def pairing (q : Prog) (x : Ctx) (n : Nat) (ea eb : List Sv) (e : Core) (t : Two) : Walk (Ctx × Sv × Sv) := do
  let T := (← here).T
  let done : Walk (Ctx × Sv × Sv) := match two T q deep x n ea eb e t with
    | some r => pure r
    | none => lost "an image"
  let cased := fun (tr : Case Unit) => do
    let ev := fun (c : Cube) => (sev q c n ea e).bind fun _ => sev q c n eb e
    inner (tree x ev true tr fun y _ => do seek true y.cube ev; ended y)
    done
  let args := fun (n : Nat) (es : List Core) (ts : List Two) => do
    if es.length != ts.length then lost "another number of parts"
    let mut y := x
    for (e, t) in es.zip ts do y := (← pairing q y n ea eb e t).1
    done
  match t with
  | .plain =>
    look true x.cube fun c => okay (sev q c n ea e) && okay (sev q c n eb e)
    done
  | .same _ tr | .apart _ _ tr => cased tr
  | .parts kids => match n, e with
    | n + 1, .con _ es | n + 1, .list es | n + 1, .op _ es => args n es kids
    | _, _ => lost "another shape"
  | .call kid => match n, e with
    | n + 1, .call f es =>
      match sEvals (sev q x.cube n ea) es, sEvals (sev q x.cube n eb) es, nth q.funcs f with
      | .ok as, .ok bs, some b => pairing q x n (sFrame as []) (sFrame bs []) b kid
      | _, _, _ => lost "a call"
    | _, _ => lost "another shape"
  | .each kids => match n, e with
    | n + 1, .collect d b =>
      match sElements x.cube (sev q x.cube n ea d), sElements x.cube (sev q x.cube n eb d) with
      | .ok ss, .ok ts =>
        if ss.length != ts.length || ss.length != kids.length then lost "another number of elements"
        let mut y := x
        for ((s, t), k) in (ss.zip ts).zip kids do y := (← pairing q y n (s :: ea) (t :: eb) b k).1
        done
      | _, _ => lost "a domain"
    | _, _ => lost "another shape"

def free : Cube → Sx Unit := fun _ => .ok ()

/-- The spec answers from every image. -/
def answering (x : Ctx) (env : List Sv) (act : Act) (t : Cert (Case Unit)) (subs : Subs (Case Unit)) :
    Walk Unit :=
  action (fun x _ t => tree x free true t fun y _ => ended y) (.groups subs) x [] budget env act t

def imaged (r : Refined) (x : Ctx) (a b : Sv) (t : Two) : Walk (Ctx × Sv × Sv) :=
  pairing r.table x budget [a] [b] (.call r.map [.var 0]) t

def seeing (c : Context) (h : Hint) (r : Refined) (t : MapCert) : Walk Unit :=
  action (fun x s t' => tree x free true t' fun x d => do
      let (y, a, _) ← imaged r x s s d.two
      look false y.cube fun c => lands_ c d.cells t.image.cube t.image.shape a
      ended y)
    (.groups t.seenSubs) (source c h) [] budget [h.shape] (.ret (.var 0)) t.seen

def opening (i : Nat) (r : Refined) (t : MapCert) : Walk Unit :=
  action (fun x s t' => proving (tree x free true t' fun x d => do
      let (y, a, _) ← imaged r x s s d.two
      look false y.cube fun c => lands_ c d.cells t.image.cube t.image.shape a
      inner (tree y free true d.path fun z ps => do
        look true z.cube fun c => reaches r { z with cube := c } [] (.call r.init []) ps a
        ended z)
      let _ ← boundsOf y.cube
      if (← here).chosen && few y.cube s then modify fun t => { t with starts := t.starts + 1 }
      ended y))
    (.groups t.openedSubs) nothing [] budget [] (.call i []) t.opened

def moving (c : Context) (h : Hint) (r : Refined) (t : MapCert) : Walk Unit :=
  action (fun x s t' => do
      let some (_, [a, b]) := s.fields x.cube | lost "a step is no pair"
      tree x free true t' fun x d => do
        let (y, a, b) ← imaged r x a b d.two
        look false y.cube fun c => lands_ c d.cells t.image.cube t.image.shape b
        inner (tree y free true d.how fun z how => do
          look true z.cube fun c => allowed r a b { z with cube := c } how
          ended z)
        ended y)
    (.groups t.movedSubs) (source c h) [] (budget + 1) [h.shape] (paired c.base.next) t.moved

/-! ## The parts of a proof -/

/-- What a symbolic proof is made of. All of it is read off the proof term. -/
structure Parts where
  context : Context
  place : Nat
  hint : Hint
  frames : List Frame
  start : Cert Landing
  startSubs : Subs Landing
  step : StepCert
  edges : Option (Judged × Hint × List Frame × Cert Landing × Subs Landing × EdgeCert) := none
  maps : List (Refined × MapCert) := []

structure Report where
  /-- What goes through the states in some form. -/
  reasons : Array String := #[]
  /-- What is not known to be a relation. -/
  unknown : Array String := #[]
  leaves : Array (String × Nat) := #[]
  /-- The cells of the state that can differ, those that a duty depends on, and how many each duty does. -/
  cells : Nat := 0
  live : Nat := 0
  slices : List Nat := []
  starts : Nat := 0
  untraced : Nat := 0
  /-- The audit could not follow the proof, so it does not say that states are listed. -/
  lost : Bool := false

/-- The most places where a certificate cuts one form by itself. A relation needs three cases, less, equal and more, and so
two places. With more, the values of the form are taken in blocks, even if each number in it stays open. -/
def places : Nat := 2

def Tally.sliced (t : Tally) : Nat :=
  (t.cuts.map (·.2.1)).eraseDups.foldl (fun n f => max n ((t.cuts.filter (·.2.1 == f)).map (·.2.2)).eraseDups.length) 0

def Report.add (r : Report) (name : String) (t : Tally) : Report :=
  { r with
    reasons := r.reasons ++ (if t.sliced > places then t.reasons.push s!"{name}: a form is cut at {t.sliced} places"
      else t.reasons).filter (!r.reasons.contains ·)
    leaves := r.leaves.push (name, t.leaves)
    starts := r.starts + t.starts
    untraced := r.untraced + t.untraced }

def Report.say (r : Report) (whys : List String) : Report :=
  { r with reasons := r.reasons ++ (whys.eraseDups.filter (!r.reasons.contains ·)).toArray }

def Report.ask (r : Report) (whys : List String) : Report :=
  { r with unknown := r.unknown ++ (whys.eraseDups.filter (!r.unknown.contains ·)).toArray }

/-! ### Branches against duties -/

/-- Backwards from the cells that the properties read, over what each step changes. -/
def liveCells (flows : Nat → List Nat) (goal : List Nat) : List Nat := Id.run do
  let mut live := goal.eraseDups
  let mut left := live
  while !left.isEmpty do
    let i :: rest := left | break
    let new := ((flows i).filter (!live.contains ·)).eraseDups
    live := live ++ new
    left := rest ++ new
  return live

/-- Whether a branch goes through the states of these cells, or through all but a few, or through those of all cells but
one. A comparison leaves a number open, unless the source itself asks for the one value. So a number with one value left
was taken value by value, however much of the rest of the state is still open. Of two cells one may be split, or no flag
could be. -/
def enumerates (root : Cube) (slice : List Nat) (r : Rest_) : List String :=
  -- A cell of which nothing is written down counts as known.
  let size := fun i => (r.sizes.lookup i).getD 1
  let parts := fun i => match nth root.doms i with
    | some (.fin vs) => vs.any composite
    | _ => false
  let single := slice.filter (size · == 1)
  -- A number that is cut into blocks of a few values is as good as listed.
  let blocks := slice.filter r.blocks.contains
  (if slice.length ≥ 2 && !single.isEmpty && slice.foldl (fun n i => min (n * size i) (small + 1)) 1 ≤ small then
    [s!"leaves no more than {small} states of the cells that it depends on"] else []) ++
  (if slice.length ≥ 3 && single.length + 1 == slice.length then
    ["leaves only one of the cells that it depends on"] else []) ++
  (if !blocks.isEmpty then ["takes a number a few values at a time"] else []) ++
  (if slice.length == 1 && single.any parts then ["splits the one value that it depends on into its cases"] else [])

/-- Whether a branch that fixes these cells goes through states. With one flag alone it may, or no flag could be split. -/
def listsAll (root : Cube) (cells : List Nat) : Bool :=
  let many := fun i => match nth root.doms i with
    | some (.fin vs) => vs.length > 2
    | _ => false
  cells.length ≥ 2 || cells.any many

/-- What the runs over the source state have in common: each cell that is split is one that the source reads, and no
branch goes through the states of all that one duty depends on. -/
def together (root : Cube) (duties : Option (List (Name_ × List Nat))) (cells : List Nat) (runs frames : List Tally)
    (r : Report) : Report × List (Name_ × List Nat) := Id.run do
  let read := (runs.flatMap (·.read)).eraseDups
  let mut r := r
  for t in runs do
    let unread := t.used.filter (!read.contains ·)
    unless unread.isEmpty do
      r := r.say [s!"splits: no branch or guard of the source reads the cells {unread.mergeSort}, " ++
        "which are split or asked about"]
  let some duties := duties
    | return ({ r.say ["what the claim depends on is not known"] with lost := true }, [(⟨"state", none⟩, cells)])
  -- A claim that reads no cell is about the steps themselves, and so about each cell that they read.
  let duties := if duties.any fun d => d.1.name == "claim" && !d.2.isEmpty then duties
    else read.map (fun i => (⟨"claim", none⟩, [i])) ++ duties
  -- Every claim is about the steps as well: that there is one, and where it goes. That is one duty about all that the
  -- source reads, so no cell that a branch may split is without a duty.
  let duties := duties ++ [(⟨"steps", none⟩, read)]
  let flows := fun i => runs.flatMap fun t => t.flows.getD i []
  let slices := (duties.map fun (name, goal) =>
    let slice := (liveCells flows (goal.filter cells.contains)).filter cells.contains
    (name, cells.filter slice.contains)).eraseDups
  r := { r with live := (slices.flatMap (·.2)).eraseDups.length, slices := slices.map (·.2.length) }
  let whole := cells.filter fun i => slices.any fun (name, slice) => name.name != "steps" && slice.contains i
  let moved := cells.filter fun i => slices.any fun (name, slice) => name.name == "steps" && slice.contains i
  for t in runs ++ frames do
    for (_, rest, what) in t.shut.toList do
      for (whole, about) in [(whole, "the claim depends on"), (moved, "the steps depend on")] do
        if listsAll root whole && whole.all fun i => rest.fixed &&& (1 <<< i) != 0 then
          r := r.say [s!"{what}: a branch fixes every cell that {about}"]
      -- A branch in the proof of one duty is held against that duty, and one that all share against each.
      let mine := match rest.duty with
        | some d => slices.filter (·.1.is == some d)
        | none => []
      for (name, slice) in if mine.isEmpty then slices else mine do
        for why in enumerates root slice rest do
          r := r.say [s!"{what}: for a duty of the {name.name}, a branch {why}"]
  return (r, slices)

/-- The same for cells of their own. -/
def alone (p : Place) (t : Tally) (r : Report) : Report :=
  r.say (t.shut.toList.flatMap fun (_, rest, what) =>
    (enumerates p.root p.cells rest).map fun why => s!"{what}: a branch {why}")

def starting' (c : Context) (h : Hint) (i : Nat) (frames : List Frame) (cert : Cert Landing) (subs : Subs Landing)
    (what : String) (r : Report) : IO Report := do
  let T := tables c.base.prog h
  let mut r := r
  for (f, i) in frames.zipIdx do
    let (t, _, place) ← deciding T h (← skeletonOf c h []) f s!"{what} frame {i}" (start := true)
    r := alone place t (r.add s!"{what} frame {i}" t)
  let t ← run { T, frames, what, opening := true } (starting c h i cert subs)
  r := r.add what t
  if t.starts > 0 then r := { r with reasons := r.reasons.push s!"{what}: {t.starts} starts are tried one by one" }
  return r

def Parts.report (p : Parts) : IO Report := do
  let c := p.context
  let h := p.hint
  let T := tables c.base.prog h
  let root := h.room
  let cells := openCells root h.shape
  let base ← skeletonOf c h p.step.frames
  let mut r : Report := { cells := cells.length }
  r ← starting' c h p.place p.frames p.start p.startSubs "start" r
  let mut whole := []
  for (f, i) in p.step.frames.zipIdx do
    let (t, same, place) ← deciding T h base f s!"frame {i}"
    r := r.add s!"frame {i}" t
    if same then whole := t :: whole
    else r := alone place t r
  let own ← run { base with what := "own" } (owning c h p.step)
  let step ← run { base with what := "step" } (stepping c h p.step)
  r := (r.add "own" own).add "step" step
  let mut runs := [own, step]
  let mut duties : Option (List (Name_ × List Nat)) := some []
  let more := fun (name : Name_) (new : Option (List (List Nat))) (old : Option (List (Name_ × List Nat))) => do
    pure ((← old) ++ (← new).map (name, ·))
  for f in c.base.invariants do
    duties := more ⟨"claim", some (.model, f)⟩ (reads (T .model) (bare root) [h.shape] f [.var 0]) duties
  for ((tb, f), i) in h.preds.zipIdx do
    duties := more ⟨s!"predicate {i}", some (tb, f)⟩ (reads (T tb) (bare root) [h.shape] f [.var 0]) duties
  -- What the source asks for besides its promises: the ranges of its numbers, its constraints and where it may end.
  if c.base.bounded then
    for i in cells.filter (isCount root) do duties := more ⟨"range", none⟩ (some [[i]]) duties
  for k in c.filters do
    duties := more ⟨"constraints", some (.model, k.pred)⟩ (reads (T .model) (bare root) [h.shape] k.pred [.var 0]) duties
  if c.base.deadlock then
    if let some f := c.base.terminal then
      duties := more ⟨"end", some (.model, f)⟩ (reads (T .model) (bare root) [h.shape] f [.var 0]) duties
  let n := root.doms.length
  let paired := fun (q : Prog) (f : Nat) => (reads q (twice (bare root)) [h.shape, shift n h.shape] f [.var 0, .var 1]).map
    (·.map fun is => (is.map (· % n)).eraseDups)
  for k in c.steps do duties := more ⟨"step constraints", none⟩ (paired (T .model) k.pred) duties
  if let some (e, h', frames, cert, subs, t) := p.edges then
    let (unknown, listed) := hintReasons e.states.base.prog (tables e.states.base.prog h') h' []
    r := (r.ask (unknown.map ("table " ++ ·))).say (listed.map ("table " ++ ·))
    r ← starting' e.states h' e.place frames cert subs "table start" r
    let edge ← run { base with what := "edge" } (edging c h e.properties t)
    r := r.add "edge" edge
    runs := edge :: runs
    for k in e.properties do duties := more ⟨"claim", none⟩ (paired (T .steps) k.pred) duties
  for ((q, t), i) in p.maps.zipIdx do
    let im := t.image
    let spec ← ({ T := fun _ => q.table, root := im.cube, cells := openCells im.cube im.shape, what := s!"image {i}" }
      : Place).arbitrary
    r := r.ask ((Grammar.outside q.table im.shape im.cube [] []).map (s!"image {i}: " ++ ·))
    let next ← run spec (answering ⟨im.cube, []⟩ [im.shape] (.call q.next [.var 0]) im.next im.nextSubs)
    r := alone spec next (r.add s!"image {i}" next)
    r := r.add s!"image start {i}" (← run { T := fun _ => q.table, what := s!"image start {i}" }
      (answering nothing [] (.call q.init []) im.init im.initSubs))
    let opened ← run { T, what := s!"opened {i}", opening := true } (opening p.place q t)
    r := r.add s!"opened {i}" opened
    if opened.starts > 0 then r := r.say [s!"opened {i}: {opened.starts} starts are tried one by one"]
    let seen ← run { base with what := s!"seen {i}" } (seeing c h q t)
    let moved ← run { base with what := s!"moved {i}" } (moving c h q t)
    r := (r.add s!"seen {i}" seen).add s!"moved {i}" moved
    runs := moved :: seen :: runs
    duties := more ⟨"claim", none⟩ (reads q.table (bare root) [h.shape] q.map [.var 0]) duties
  let (r', slices) := together root duties cells runs whole r
  let (unknown, listed) := hintReasons c.base.prog T h slices
  return (r'.ask unknown).say listed

end F0.V11.Sym.General

/-! ## From an audited root to its certificates

The theorems of the library say which hint and which trees the kernel has checked: they are arguments of the same
application as the checks. So they are taken from there, and not from constants with a certain name. -/

namespace F0.V11.Sym.General
open Lean Meta

/-- What a proof is, as far as the audit can tell from its form. -/
inductive Verdict where
  /-- An induction over an arbitrary state, by reviewed relations. -/
  | general
  /-- An induction that needs a finite proof for one of its duties. -/
  | mixed
  /-- A proof by a list of states. -/
  | finite
  /-- An induction that goes through the states, or through a list of them, in another form. -/
  | enumerated
  /-- Something that no rule here covers. -/
  | unclassified
  deriving BEq, Repr

def Verdict.name : Verdict → String
  | .general => "general"
  | .mixed => "mixed"
  | .finite => "finite"
  | .enumerated => "enumerated"
  | .unclassified => "unclassified"

/-- The modules that this one is made of. What they define is reviewed, and what a proof adds is not. -/
def library (env : Environment) : NameSet := madeOf env ``Tally

def reviewed (env : Environment) (lib : NameSet) (n : Name) : Bool := match env.getModuleIdxFor? n with
  | some i => lib.contains env.header.moduleNames[i.toNat]!
  | none => false

/-- The arguments of a theorem by the names of its binders. -/
def arguments (e : Expr) : MetaM (Name → MetaM Expr) := do
  let .const n _ := e.getAppFn | throwError "no theorem"
  let names ← forallTelescope (← getConstInfo n).type fun xs _ => xs.mapM (·.fvarId!.getUserName)
  let args := e.getAppArgs
  unless args.size == names.size do throwError "{n} does not have all of its arguments"
  return fun name => match names.idxOf? name with
    | some i => pure args[i]!
    | none => throwError "{n} has no argument {name}"

/-- The theorem that a proof applies in the end. Only what the proof itself defines is unfolded, and casts along an
equality between values. -/
partial def applied (lib : NameSet) (wanted : List Name) (e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  if fuel == 0 then throwError "the proof is too deep"
  let e := e.consumeMData.headBeta
  let .const n us := e.getAppFn | throwError "the proof does not end in a theorem that the audit knows"
  if wanted.contains n then return e
  let args := e.getAppArgs
  if (n == ``Eq.ndrec || n == ``Eq.rec) && args.size == 6 then return ← applied lib wanted args[3]! (fuel - 1)
  if n == ``id && args.size == 2 then return ← applied lib wanted args[1]! (fuel - 1)
  if reviewed (← getEnv) lib n then throwError "the proof ends in {n}, which the audit does not know"
  let some v := (← getConstInfo n).value? (allowOpaque := true) | throwError "{n} has no proof"
  applied lib wanted ((v.instantiateLevelParams (← getConstInfo n).levelParams us).beta args) (fuel - 1)

/-- What a module of a proof may leave behind besides its declarations: places, comments, axioms, and code that nothing
runs. An attribute, an instance, a notation, a macro or an initializer has an entry in another extension. -/
def bookkeeping : List Name :=
  [`Lean.declRangeExt, `Lean.docStringExt, `Lean.exportedAxiomsExt, `Lean.modPkgExt, `Lean.extraModUses, `Lean.deprecatedModuleExt,
   `Lean.IR.declMapExt, `Lean.Compiler.LCNF.baseExt, `Lean.Compiler.LCNF.monoExt, `Lean.Compiler.LCNF.impureSigExt,
   `Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt]

/-- The types of what the generated file of a proof defines are made of these. -/
def written : List Name :=
  [``Surface.Graph, ``String, ``Nat, ``Context, ``F0.Canonical.Coverage, ``Filter, ``Hint, ``Frame, ``Cert, ``Subs,
   ``Pick, ``StepCert, ``EdgeCert, ``Judged, ``Refined, ``MapCert, ``Standing, ``Occurrence, ``Landing, ``List, ``Prod]

/-- What the modules of a proof have that its generated file would not have. That file defines certificates and proves
theorems. Nothing here runs what a proof defines, so the rest could not change the answer. It is refused all the same,
so that nobody has to think about what it could do. -/
def strange (env : Environment) (lib : NameSet) : Array String := Id.run do
  let mut out := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if lib.contains m then continue
    for (n, entries) in d.entries do
      let n := privateToUserName n
      unless entries.isEmpty || bookkeeping.contains n do out := out.push s!"{m} has entries of {n}"
    for c in d.constants do
      let fine := match c with
        | .thmInfo _ => true
        | .defnInfo v =>
          v.safety matches .safe && !v.type.isForall && v.type.getUsedConstants.all written.contains
        | _ => false
      unless fine do out := out.push s!"{m} declares {c.name}, which is no part of a generated proof"
  return out

/-- A value from the term, as the kernel reads it. -/
def valueOf {α} (one : Lean.Expr → Term.Read α) (e : Expr) : MetaM α := do
  match one (← instantiateMVars e) (← getEnv) with
  | .ok a => return a
  | .error why => throwError why

section
variable (lib : NameSet)

/-- The refinement certificates, in the order of the requests. -/
partial def mapsOf (e : Expr) : MetaM (List (Refined × MapCert)) := do
  let e ← applied lib [``Mapped.cons, ``Mapped.nil] e
  if e.isAppOf ``Mapped.nil then return []
  let arg ← arguments e
  let one := (← valueOf Term.read_F0_V11_Refined (← arg `r), ← valueOf Term.read_F0_V11_Sym_MapCert (← arg `t))
  return one :: (← mapsOf (← arg `rest))

/-- The certificates of a root, from the theorem that it applies. -/
def partsOf (root : Name) : MetaM Parts := do
  let claims := [`SourceStatementV11.claim, `StepStatementV11.claim, `RefineStatementV11.claim]
  let some v := (← getConstInfo root).value? (allowOpaque := true) | throwError "{root} has no proof"
  let claim ← applied lib claims v
  let some last := claim.getAppArgs.back? | throwError "a claim without a proof"
  let e ← applied lib [``Sym.safe, ``Sym.safeS, ``Sym.safeR, ``Sym.safeSR] last
  let arg ← arguments e
  let landing := Term.read_F0_V11_Sym_Cert (Term.read_F0_V11_Sym_Case Term.read_F0_V11_Sym_Land)
  let subs := Term.list (Term.pair landing (Term.list landing))
  let hint := Term.read_F0_V11_Sym_Hint
  let frames := Term.list Term.read_F0_V11_Sym_Frame
  let p : Parts := {
    context := ← valueOf Term.read_F0_V11_Context (← arg `c)
    place := ← valueOf Term.nat (← arg `i)
    hint := ← valueOf hint (← arg `h)
    frames := ← valueOf frames (← arg `frames)
    start := ← valueOf landing (← arg `cert)
    startSubs := ← valueOf subs (← arg `subs)
    step := ← valueOf Term.read_F0_V11_Sym_StepCert (← arg `t) }
  let edges ← if e.isAppOf ``Sym.safeS || e.isAppOf ``Sym.safeSR then
      pure (some (← valueOf Term.read_F0_V11_Sym_Judged (← arg `e), ← valueOf hint (← arg (.mkSimple "h'")),
        ← valueOf frames (← arg (.mkSimple "frames'")), ← valueOf landing (← arg (.mkSimple "cert'")),
        ← valueOf subs (← arg (.mkSimple "subs'")), ← valueOf Term.read_F0_V11_Sym_EdgeCert (← arg `u)))
    else pure none
  let maps ← if e.isAppOf ``Sym.safeR || e.isAppOf ``Sym.safeSR then mapsOf lib (← arg `maps) else pure []
  return { p with edges, maps }

end

def Report.json (r : Report) (v : Verdict) (reasons : Array String) : Json :=
  let leaves : Nat := r.leaves.foldl (fun n (_, k) => n + k) 0
  .mkObj [("verdict", v.name), ("form_general", v == .general), ("reasons", toJson reasons), ("leaves", toJson leaves),
    ("runs", .mkObj (r.leaves.toList.map fun (name, k) => (name, toJson k))), ("cells", r.cells), ("live", r.live),
    ("starts", r.starts)]

end F0.V11.Sym.General

open Lean F0029.B0.V1.Inventory

/-! ## Is the proof general?

The kernel says that the claim holds. This says how it was proved, which the claim leaves open. A proof that lists the
states in some form is as true as any other, but it says nothing about a larger model. So it keeps its verdict, and
`form_general` is false. It is false as well for whatever the rules do not cover. The answer is about the form alone: who wrote the hint is
not asked, and `form_general` is no credit for anything.

No rule looks at the name of a model, a file or a digest. -/

/-- More proofs by a list of states, or of orbits. -/
def finiteProofs : List Name := closures ++
  [`F0.V11.closedO, `F0.V11.closedO_sound, `F0.V11.closedStarts, `F0.V11.safeO, `F0.V11.closedT, `F0.V11.closedB,
   `F0.V11.closedF, `F0.V11.unclosedB, `F0.V11.unclosedF, `F0.V11.holdsT, `F0.V11.holdsF, `F0.V11.holds_of,
   `F0.V11.Compose.safeQ, `F0.V11.Specialize.safeG, `F0.V11.Specialize.safeGC, `F0.V11.Handle.safeH,
   `F0.V11.Handle.safeHC, `F0.V11.Tree.safeS, `F0.V11.Tree.safeSC, `F0.V11.Tree.safeR,
   `F0.V11.Tree.safeRC, `F0.V11.Clean, `F0.V11.CleanC, `F0.V11.startsC]

/-- The claims whose certificates are followed. Any other claim is `unclassified`, and so is one that is added later.
Progress and rankings are among them: they rest on a region, a rank and a helper as well, which can list states like an
invariant can, and nothing here looks at those. -/
def followed : List Name := [`SourceStatementV11.Claim, `StepStatementV11.Claim, `RefineStatementV11.Claim]

open F0.V11.Sym.General in
/-- Say of an audited root how it is proved. The other audits throw. This one does not, because what it finds is no
fault of the proof. The report is one line of JSON behind the word GENERALITY. -/
def auditGeneral (root : Name) (needs : List Name) (file : String) : Inspect Unit := do
  let env ← getEnv
  let used ← constants env root
  let say := fun (v : Verdict) (why : Array String) (r : Report) =>
    logInfo m!"GENERALITY {(r.json v why).compress}"
  if let some n := finiteProofs.find? used.contains then
    let verdict := if used.contains `F0.V11.Sym.covers then Verdict.mixed else .finite
    return ← say verdict #[s!"uses {n}, which goes through a list of states"] {}
  try auditSym root needs file catch e =>
    return ← say .unclassified #[s!"the audit of the root fails: {← e.toMessageData.toString}"] {}
  let claim := (env.find? root).bind fun c => c.type.consumeMData.getAppFn.constName?
  unless claim.any followed.contains do
    return ← say .unclassified #[s!"{claim.getD .anonymous} is no claim whose certificates are followed"] {}
  let strange := strange env (← grantedBy env ``Tally)
  unless strange.isEmpty do return ← say .unclassified strange {}
  let found ← Elab.Command.liftTermElabM do
    try
      let p ← partsOf (library env) root
      let r ← p.report
      pure (Except.ok r)
    catch e => pure (Except.error (← e.toMessageData.toString))
  match found with
  | .ok r =>
    let verdict := if r.lost then Verdict.unclassified else if !r.reasons.isEmpty then .enumerated else
      if r.unknown.isEmpty then .general else .unclassified
    say verdict (r.reasons ++ r.unknown) r
  | .error why => say .unclassified #[why] {}

/-- The same for roots of a module that is not imported where this runs. So no notation, macro or initializer of the
proof is in force here, not even while this command is read. -/
def auditGeneralOf (module : Name) (roots needs : List Name) (file : String) : Inspect Unit := do
  let here ← getEnv
  let some i := here.getModuleIdxFor? ``auditGeneral | throwError "the audit has to be imported"
  let env ← importModules (loadExts := false) #[{ module }, { module := here.header.moduleNames[i.toNat]! }] {}
  setEnv env
  try for root in roots do auditGeneral root needs file finally setEnv here
