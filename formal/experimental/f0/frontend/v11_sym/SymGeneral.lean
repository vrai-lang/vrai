import SymRefine
import SymAudit
import Lean.Meta.Eval

/-!
# Is a symbolic proof general?

The kernel accepts a proof that lists the states in some form as gladly as one by a relation. This module tells them
apart, for the audit of a root. It decides nothing about what is true.

A certificate is followed as the kernel follows it, and what is left of the state at each leaf is held against what
each duty depends on. The predicates of the hint are held against a short list of reviewed forms.
-/

/-! ## What a cube still leaves open -/

namespace F0.V11.Sym.General

/-- The least and the greatest number that a cell can hold, where one is known. -/
abbrev Span := Option Int × Option Int

def isNumber : V → Bool
  | .int _ | .bool _ => true
  | _ => false

def spanOf : Dom → Span
  | .fin (v :: vs) => if (v :: vs).all isNumber then
      let ns := vs.map num
      (some (ns.foldl min (num v)), some (ns.foldl max (num v))) else (none, none)
  | .mark .. => (some 0, some 1)
  | _ => (none, none)

/-- The least value of `a · x`. -/
def leastOf (a : Int) (s : Span) : Option Int := if a ≥ 0 then s.1.map (a * ·) else s.2.map (a * ·)

/-- What one fact `k + Σ a · x ≤ 0` says of each of its cells, given the spans of the others. -/
def tighten (spans : Array Span) (f : Atom) : Array Span := Id.run do
  let mut out := spans
  for ((a, i), at_) in f.ts.zipIdx do
    if a == 0 then continue
    let rest := f.ts.zipIdx.foldl (init := some f.k) fun sum ((b, j), k) =>
      if k == at_ then sum else do pure ((← sum) + (← leastOf b (spans[j]?.getD (none, none))))
    let some rest := rest | continue
    let (lo, hi) := out[i]?.getD (none, none)
    if a > 0 then
      let top := (-rest).fdiv a
      out := out.setIfInBounds i (lo, some (hi.elim top (min top)))
    else
      let low := -((-rest).fdiv (-a))
      out := out.setIfInBounds i (some (lo.elim low (max low)), hi)
  return out

/-- Bounds from the domains and a few rounds over all facts, so also those that several facts give together. -/
def spansOf (c : Cube) : Array Span := Id.run do
  let mut spans := (c.doms.map spanOf).toArray
  for _ in [0:4] do
    for f in c.facts do spans := tighten spans f
  return spans

/-- No state is in the cube. -/
def empty (c : Cube) (spans : Array Span) : Bool :=
  spans.any (fun | (some lo, some hi) => decide (hi < lo) | _ => false) || c.doms.any fun | .fin [] => true | _ => false

/-- The cube leaves this cell at most one value. -/
def fixed (c : Cube) (spans : Array Span) (i : Nat) : Bool :=
  let (lo, hi) := spans[i]?.getD (none, none)
  let inside := fun (v : V) => !isNumber v ||
    (lo.all (fun a => decide (a ≤ num v)) && hi.all (fun b => decide (num v ≤ b)))
  match nth c.doms i with
  | some (.fin vs) => decide ((vs.filter inside).length ≤ 1)
  | some .int => match lo, hi with
    | some a, some b => decide (a ≥ b)
    | _, _ => false
  | some .any => false
  | some (.mark ..) | none => true

def bitCells : Bit → List Nat
  | .lit _ => []
  | .cell i => [i]
  | .any is => is

partial def cellsIn : Sv → List Nat
  | .val _ => []
  | .cell i => [i]
  | .con _ as => (as.map cellsIn).flatten
  | .list xs => (xs.map cellsIn).flatten
  | .lin _ ts => ts.map (·.2)
  | .pick gs xs => (gs.map bitCells).flatten ++ (xs.map cellsIn).flatten

/-- The cells of a term that can differ, before any case. -/
def openCells (c : Cube) (s : Sv) : List Nat :=
  let spans := spansOf c
  (cellsIn s).eraseDups.filter fun i => !fixed c spans i

/-- A form that gives every assignment of its cells another number, like the digits of a code. One question about it
is a question about all of them at once. -/
def packed (c : Cube) (a : Atom) : Bool := Id.run do
  let spans := spansOf c
  let mut terms : Array (Nat × Option Nat) := #[]
  for (b, i) in a.ts do
    if b == 0 then continue
    match spans[i]?.getD (none, none) with
    | (some lo, some hi) => if lo < hi then terms := terms.push (b.natAbs, some (hi - lo).toNat)
    | _ => terms := terms.push (b.natAbs, none)
  if terms.size < 2 then return false
  let mut sum := 0
  for ((b, width), k) in (terms.qsort fun x y => x.1 < y.1).toList.zipIdx do
    if b ≤ sum then return false
    match width with
    | some w => sum := sum + b * w
    | none => if k + 1 < terms.size then return false
  return true

/-- The parts of a value that can differ between the values of a list, if they differ as they like: one list for each
constructor and length, and any choice of parts is in it. Other lists relate the parts to each other. -/
partial def rectangular (vs : List V) : Bool := Id.run do
  let parts : V → Option (Nat × List V)
    | .con t as => some (t + 1, as)
    | .list xs => some (0, xs)
    | _ => none
  let split := vs.filterMap parts
  let whole := (vs.filterMap fun | .list xs => some xs | _ => none).flatten.eraseDups
  let subsets := split.length == vs.length && split.all (·.1 == 0) && vs.eraseDups.length == 2 ^ whole.length &&
    split.all fun (_, xs) => xs.eraseDups.length == xs.length
  if subsets then return true
  let mut left := split
  while true do
    let (t, as) :: _ := left | break
    let (these, others) := left.partition fun (u, bs) => u == t && bs.length == as.length
    left := others
    let columns := (List.range as.length).map fun i => (these.filterMap fun (_, bs) => bs[i]?).eraseDups
    if (these.eraseDups.length != columns.foldl (fun n c => n * c.length) 1) || !columns.all rectangular then return false
  return true

/-- A value with two parts or more. -/
def composite (v : V) : Bool := match v with
  | .con _ (_ :: _ :: _) | .list (_ :: _ :: _) => true
  | _ => false

/-- A number, and not one that only tells two things apart. -/
def isCount (root : Cube) (i : Nat) : Bool := match nth root.doms i with
  | some (.fin vs) => vs.length > 2 && vs.any (· matches .int _)
  | some .int => true
  | _ => false

/-- How many values the cube leaves this cell. Every number above `most` is given as the next one. -/
def sizeOf_ (c : Cube) (spans : Array Span) (most : Nat) (i : Nat) : Nat :=
  let (lo, hi) := spans[i]?.getD (none, none)
  let inside := fun (v : V) => !isNumber v || (lo.all (fun a => decide (a ≤ num v)) && hi.all (fun b => decide (num v ≤ b)))
  let n := match nth c.doms i with
    | some (.fin vs) => (vs.filter inside).length
    | some .int => match lo, hi with
      | some a, some b => (b - a + 1).toNat
      | _, _ => most + 1
    | some .any => most + 1
    | some (.mark ..) | none => 1
  min n (most + 1)

/-! ## The replay

This follows a certificate as `check` does. Nothing here decides whether it is accepted: the kernel has done that.
Wherever the two could part, for example if a tree has another number of cases than its move opens, the replay stops,
and a proof that cannot be replayed gets no credit. -/

structure Place where
  T : Tables
  frames : List Frame := []
  /-- The cube of the arbitrary state, before any case, and its cells that can differ. Empty for the starts. -/
  root : Cube := ⟨[], []⟩
  cells : List Nat := []
  /-- Several values were tried on the way here. -/
  chosen : Bool := false
  /-- The cases on the way here, by number, each with what takes it back. -/
  asked : List (Nat × Move × (Cube → Cube)) := []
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
has if the questions of the source itself are not counted, and one more than `small` stands for any larger number. -/
structure Rest_ where
  /-- The predicate that is proved here, if it is just one. -/
  duty : Option (Table × Nat)
  fixed : Nat
  sizes : List Nat
  deriving BEq

def Rest_.key (r : Rest_) : String := s!"{r.duty.map fun (tb, f) => (codeOf tb, f)} {r.fixed} {r.sizes}"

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
  fresh : Nat := 0
  untraced : Nat := 0

abbrev Walk := ReaderT Place (StateRefT Tally IO)

def here : Walk Place := fun p => pure p

def lost {α} (what : String) : Walk α := do
  throw (.userError s!"{(← here).what}: cannot be replayed: {what}")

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

/-- The cube with what the hypotheses leave of each cell that they ask for. So a cell that is another name for one that
is fixed is fixed as well. -/
partial def settle (T : Tables) (hyps : List Hyp) (c : Cube) (rounds : Nat := 8) : Cube := Id.run do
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
  if changed && rounds > 0 then return settle T hyps c (rounds - 1)
  return c





def leaf : Walk Unit := do
  modify fun t => { t with leaves := t.leaves + 1 }

/-- How much of the state is left at the end of a branch. -/
def ended (x : Ctx) : Walk Unit := do
  leaf
  let p ← here
  unless p.cells.isEmpty do
    let c := settle p.T x.hyps x.cube
    let spans := spansOf c
    let shut := p.cells.filter (fixed c spans)
    let { played, guarded, .. } ← get
    -- A number that is split into its values was not asked for, even if the evaluator then reads the value.
    let given := p.asked.filter fun (id, m, _) => match m with
      | .split i => guarded.contains id && !isCount p.root (about x.cube i)
      | _ => played.contains id
    let own := if given.isEmpty then c
      else settle p.T x.hyps (given.foldl (fun c (_, _, undo) => undo c) x.cube)
    let ownSpans := spansOf own
    let rest : Rest_ := ⟨p.duty, shut.foldl (fun b i => b ||| (1 <<< i)) 0, p.cells.map (sizeOf_ own ownSpans small)⟩
    unless empty c spans do modify fun t =>
      { t with shut := t.shut.insertIfNew rest.key (rest, p.what) }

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
  let id := (← get).fresh
  match met, undo with
  | false, some undo => modify fun t => { t with fresh := id + 1, owed := ⟨id, undo⟩ :: t.owed }
  | _, _ => modify fun t => { t with fresh := id + 1 }
  let asked := match undo with
    | some undo => [(id, m, undo)]
    | none => []
  if met && source then modify fun t => { t with played := id :: t.played }
  for (y, kid) in ys.zip kids do
    branch_ (withReader (fun p => { p with chosen := p.chosen || ys.length > 1, asked := asked ++ p.asked }) (go y kid))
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
  | .move m kids => cases x m (wants T x.cube n env a) true kids fun y t => go y s n env a t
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
        inner (total .model x m env e g)
        go (x.assume ⟨.model, m, env, e, true⟩) s m env b kid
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
        for (f, t) in k.fams.zip kids do branch_ (go ⟨f.cube, []⟩ s m (f.term :: env) b t)
      | .any kids =>
        seek true x.cube (fun c => sElements c (ev d c)) (guard := true)
        let .ok ss := sElements x.cube (ev d x.cube) | lost "a domain"
        if ss.length != kids.length then lost "another number of elements"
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

def binds : Pat → Nat
  | .bind => 1
  | .con _ as => (as.map binds).sum
  | .or (a :: _) => binds a
  | _ => 0

/-- The numbers of the state that a duty compares with constants other than zero, for equality or from both sides. A
condition that does so for two of them singles out a point. -/
partial def numbers (p : Prog) (root c : Cube) (d : Duty) : List Nat :=
  let number := fun (i : Nat) => match nth root.doms i with
    | some (.fin vs) => vs.length > 2 && vs.any (· matches .int _)
    | some .int => true
    | _ => false
  let one := fun (s : Sr) => match s with
    | .ok (.cell i) | .ok (.lin _ [(_, i)]) => if number i then some i else none
    | _ => none
  let constant := fun (s : Sr) => match s with
    | .ok s => match s.known c with
      | some (.int z) => z != 0
      | some (.list vs) => vs.any (· matches .int _)
      | _ => false
    | _ => false
  let rec go (env : List Sv) (n : Nat) (e : Core) : List (Nat × Nat) :=
    if n == 0 then [] else
    let ev := sev p c (n - 1) env
    let all := fun (es : List Core) => es.flatMap (go env (n - 1))
    let under := fun (d b : Core) => match sElements c (ev d) with
      | .ok ss => ss.flatMap fun s => go (s :: env) (n - 1) b
      | _ => []
    match e with
    | .op o as => all as ++ match o, as with
      | .eq, [a, b] | .ne, [a, b] | .mem, [a, b] => match one (ev a), one (ev b) with
        | some i, none => if constant (ev b) then [(i, 2)] else []
        | none, some i => if constant (ev a) then [(i, 2)] else []
        | _, _ => []
      | .rel _, [a, b] => match one (ev a), one (ev b) with
        | some i, none => if constant (ev b) then [(i, 1)] else []
        | none, some i => if constant (ev a) then [(i, 1)] else []
        | _, _ => []
      | _, _ => []
    | .ite a b c => all [a, b, c]
    | .con _ as | .list as => all as
    | .let_ a b => all [a] ++ match ev a with
      | .ok s => go (s :: env) (n - 1) b
      | _ => []
    | .call f as => all as ++ match sEvals ev as, nth p.funcs f with
      | .ok ss, some b => go (sFrame ss []) (n - 1) b
      | _, _ => []
    | .all d b | .exists_ d b | .collect d b => all [d] ++ under d b
    | .match_ e arms => all [e] ++ arms.flatMap fun (q, _, b) =>
      go (List.replicate (binds q) (.val (.bool false)) ++ env) (n - 1) b
    | _ => []
  let found := d.flatMap fun (env, n, e) => go env n e
  (found.map (·.1)).eraseDups.filter fun i => ((found.filter (·.1 == i)).foldl (fun n (_, k) => n + k) 0) ≥ 2


/-! ## The reviewed rules for predicates

A predicate of the hint is free text, so it could be a list of the reachable states. The rules below say what one may be
made of: reads of parts of the state, comparisons of one part with a constant or of parts with each other, membership,
constructor patterns, the connectives, quantifiers over plain ranges, counts, and linear forms. All calls are expanded.
Anything else is not on the list, and then the proof gets no credit. -/

/-- A term of the predicate. `now` is its value in the present case and `was` that without any case, if it has one.
`state` says that it is made from the state. -/
structure Term where
  now : Sv
  was : Option Sv
  state : Bool

abbrev Rule := ExceptT (Want ⊕ String) (StateM Nat)

partial def fromState (env : List Term) (n : Nat) : Core → Bool
  | .var i => if i < n then false else ((nth env (i - n)).map (·.state)).getD true
  | .lit _ => false
  | .op _ as | .con _ as | .list as | .call _ as => as.any (fromState env n)
  | .ite a b c => fromState env n a || fromState env n b || fromState env n c
  | .let_ a b => fromState env n a || fromState env (n + 1) b
  | .all d b | .exists_ d b | .choose d b | .collect d b => fromState env n d || fromState env (n + 1) b
  | .match_ e _ => fromState env n e
  | .store _ e => fromState env n e
  | _ => true

structure Rules where
  p : Prog
  root : Cube
  cube : Cube

namespace Rules
variable (r : Rules)

def bad {α} (why : String) : Rule α := throw (.inr why)

def eval (env : List Term) (n : Nat) (e : Core) : Rule (Option Sv) :=
  match sev r.p r.cube n (env.map (·.now)) e with
  | .ok s => pure (some s)
  | .fault => pure none
  | .need w => throw (.inl w)

def term (env : List Term) (n : Nat) (e : Core) : Rule (Option Term) := do
  let some now ← r.eval env n e | return none
  let was := match env.mapM (·.was) with
    | some olds => match sev r.p r.root n olds e with
      | .ok s => some s
      | _ => none
    | none => none
  return some ⟨now, was, fromState env 0 e⟩

/-- The cells of the state that a term is made of. -/
def cells (t : Term) : List Nat := match t.was with
  | some s => openCells r.root s
  | none => openCells r.cube t.now

/-- The values of a term, one for each way through its cases. It stops at two that are the same. -/
partial def codes (env : List Term) (n : Nat) (e : Core) (c : Cube) (seen : List V) (left : Nat) : Except String (List V) :=
  if left == 0 then .error "a value with too many cases" else
  let over := fun (cs : List Cube) => cs.foldlM (fun seen c => codes env n e c seen (left - 1)) seen
  match sev r.p c n (env.map fun t => t.was.getD t.now) e with
  | .fault => .ok seen
  | .ok (.lin k ts) => if packed c ⟨k, ts⟩ then .error "a number that is a code for several parts" else .error ""
  | .ok s => match s.known c with
    | some v => if seen.contains v then .error "" else .ok (v :: seen)
    | none => if (openCells c s).length ≥ 2 then .error "several parts are compared with a constant at once" else .error ""
  | .need (.split i) | .need (.mark i _) => match c.casesOf i with
    | some ds => over (ds.map (·.2))
    | none => .error "an unknown encoding"
  | .need (.ask a) => if packed c a then .error "a number that is a code for several parts"
    else over [c.know a, c.know a.neg]
  | .need _ => .error "an unknown encoding"

/-- A term against a constant. If each assignment of several cells gives it another value, it is a code for them. -/
def against (env : List Term) (n : Nat) (e : Core) (t : Term) : Rule Unit := do
  if (r.cells t).length < 2 then return
  match r.codes env n e r.root [] 512 with
  | .error "" => pure ()
  | .error why => bad why
  | .ok vs => if vs.length ≥ 3 then bad "a value that is a code for several parts"

/-- The items of a constant list, if they are no table of their own. -/
def plain (s : Sv) : Rule Unit := do
  if let some (.list vs) := s.known r.cube then
    unless rectangular vs do bad "a list of combined values"
    if vs.any (· matches .int _) then
      let ns := vs.map num
      let lo := ns.foldl min (ns.headD 0)
      let hi := ns.foldl max (ns.headD 0)
      if hi - lo + 1 != ns.eraseDups.length then bad "a quantifier over a chosen list of numbers"

def isEmptyList (s : Sv) : Bool := match s with
  | .val (.list []) | .list [] => true
  | _ => false

partial def go (env : List Term) (n : Nat) (e : Core) : Rule Unit := do
  let left ← get
  if left == 0 then bad "too large to check"
  set (left - 1)
  let n + 1 := n | bad "too deep to check"
  match e with
  | .lit _ | .var _ => pure ()
  | .con _ as | .list as => as.forM (go env n)
  | .store _ e => go env n e
  | .ite c a b =>
    go env n c
    let known := match (sev r.p r.cube n (env.map (·.now)) c).bind (Sv.truth r.cube) with
      | .ok b => some b
      | _ => none
    if known != some false then go env n a
    if known != some true then go env n b
  | .let_ a b =>
    go env n a
    if let some t ← r.term env n a then go (t :: env) n b
  | .call f as =>
    as.forM (go env n)
    let some b := nth r.p.funcs f | bad "an unknown function"
    let mut args := []
    for a in as do
      let some t ← r.term env n a | return
      args := t :: args
    -- The last argument is variable 0, as in `sFrame`.
    go args n b
  | .all d b | .exists_ d b | .collect d b =>
    go env n d
    let some s ← r.term env n d | return
    unless s.state do r.plain s.now
    match sElements r.cube (.ok s.now) with
    | .ok ss => for v in ss do go (⟨v, if s.state then none else some v, s.state⟩ :: env) n b
    | .need w => throw (.inl w)
    | .fault => pure ()
  | .match_ e arms =>
    go env n e
    if arms.any fun (_, g, _) => g.isSome then bad "a pattern with a condition"
    let some s ← r.term env n e | return
    match sSelect r.cube (sev r.p r.cube n) s.now [] arms with
    | .ok (some (bound, b)) => go (bound.map (⟨·, none, s.state⟩) ++ env) n b
    | .ok none | .fault => pure ()
    | .need w => throw (.inl w)
  | .op o as =>
    as.forM (go env n)
    let state := as.map (fromState env 0)
    match o, as, state with
    | .not, _, _ | .isEmpty, _, _ | .len, _, _ | .toSet, _, _ | .union, _, _ | .inter, _, _ | .diff, _, _
    | .flatten, _, _ | .min, _, _ | .max, _, _ | .sum, _, _ | .keys, _, _ | .toMap, _, _ | .proj _, _, _
    | .head, _, _ | .tail, _, _ | .concat, _, _ | .range _, _, _ | .cast .., _, _ | .neg .., _, _
    | .arith .add .., _, _ | .arith .sub .., _, _ => pure ()
    | .arith .mul .., _, [true, true] => bad "a product of two parts of the state"
    | .arith .mul .., _, _ => pure ()
    | .get, _, true :: _ | .at, _, true :: _ | .hasKey, _, true :: _ => pure ()
    | .get, _, _ | .at, _, _ | .hasKey, _, _ => bad "a lookup in a constant table"
    | .eq, [a, b], [x, y] | .ne, [a, b], [x, y] | .rel _, [a, b], [x, y] | .subset, [a, b], [x, y] =>
      if x && y then
        let (some s, some t) := (← r.term env n a, ← r.term env n b) | return
        if let (.lin k ts, .lin j us) := (s.was.getD s.now, t.was.getD t.now) then
          if packed r.root (Atom.sub ⟨k, ts⟩ ⟨j, us⟩) then bad "a number that is a code for several parts"
      else if x != y then
        let (e, other) := if x then (a, b) else (b, a)
        let (some s, some t) := (← r.term env n e, ← r.term env n other) | return
        unless isEmptyList t.now do r.against env n e s
    | .mem, [a, b], [x, y] =>
      if y then pure ()
      else if x then
        let (some s, some t) := (← r.term env n a, ← r.term env n b) | return
        if let some (.list vs) := t.now.known r.cube then
          unless rectangular vs do bad "a list of combined values"
        r.against env n a s
      else bad "a choice from a constant list"
    | _, _, _ => bad "an operator that is on no reviewed rule"
  | .choose .. | .enabled _ | .unused => bad "an expression that is on no reviewed rule"

end Rules

/-- The rules on a predicate, in each case that its reads need. -/
partial def ruled (p : Prog) (root : Cube) (shape : Sv) (f : Nat) (c : Cube) (left : Nat) : Except String Nat :=
  if left == 0 then .error "too many cases" else
  let over := fun (cs : List Cube) => cs.foldlM (fun left c => ruled p root shape f c left) (left - 1)
  match (Rules.go ⟨p, root, c⟩ [⟨shape, some shape, true⟩] budget (.call f [.var 0])).run.run 20000 |>.1 with
  | .ok () => .ok (left - 1)
  | .error (.inr why) => .error why
  | .error (.inl w) => match w with
    | .split i | .mark i _ => match c.casesOf i with
      | some ds => over (ds.map (·.2))
      | none => .error "an unknown encoding"
    | .ask a => if packed c a then .error "a number that is a code for several parts" else over [c.know a, c.know a.neg]
    | _ => .error "an unknown encoding"

/-- What is wrong with a skeleton. -/
def skeletonReasons (c : Cube) (more : List Atom := []) : List String :=
  c.doms.zipIdx.filterMap (fun (d, i) => match d with
    | .fin vs => if rectangular vs then none else some s!"cell {i} has a list of combined values as its domain"
    | .mark j vs => if !vs.any composite || rectangular vs then none
        else some s!"a mark on cell {j} is a list of combined values"
    | _ => none) ++
  (c.facts ++ more).filterMap fun a => if packed c a then some "a linear form that is a code for several cells" else none

/-- What is wrong with the skeleton and the predicates of a hint. `slices` says what each predicate depends on. -/
def hintReasons (T : Tables) (h : Hint) (slices : List (Name_ × List Nat)) :
    List String := Id.run do
  let room := h.room
  let mut out := ((skeletonReasons h.cube (h.quots.map (·.2))).map ("hint: " ++ ·)).toArray
  for ((tb, f), i) in h.preds.zipIdx do
    match ruled (T tb) room h.shape f room 4000 with
    | .ok _ => pure ()
    | .error why => out := out.push s!"predicate {i}: {why}"
    let slice := ((slices.filter (·.1.name == s!"predicate {i}")).flatMap (·.2)).eraseDups
    let a := asking T tb f h.shape slice 4000 room {}
    for why in a.reasons do out := out.push s!"predicate {i}: {why}"
    if (duties_ (T tb) (bare room) [h.shape] budget (.call f [.var 0])).any fun d =>
        (numbers (T tb) room (bare room) d).length ≥ 2 then
      out := out.push s!"predicate {i}: several numbers are compared with constants in one condition"
  return out.toList

end F0.V11.Sym.General

namespace F0.V11.Sym.General
open SourceSem (Res Gap)

/-- One frame. It has cells of its own, unless its pattern is the skeleton. -/
def deciding (T : Tables) (h : Hint) (f : Frame) (what : String) : IO (Tally × Bool) := do
  let src := ofSource f.table
  let ev := fun (c : Cube) => match sev (T f.table) c budget [f.pat] (.call f.f [.var 0]) with
    | .ok s => if (s.known c).isSome then .ok () else (.need .stuck : Sx Unit)
    | .fault => .ok ()
    | .need w => .need w
  let place : Place := { T, root := f.cube, cells := openCells f.cube f.pat, what }
  let ((), t) ← ((tree ⟨f.cube, []⟩ ev src f.tree fun y _ => do seek src y.cube ev; ended y).run place).run {}
  -- The same term, cell for cell, once each cell has a value of its own.
  let name := fun (i : Nat) => V.con i []
  let names : Cube := ⟨(List.range (max f.doms.length h.cube.doms.length)).map fun i => .fin [name i], []⟩
  return (t, names.equal f.pat h.shape)

/-- No more than a few states are left of this one. -/
def few (c : Cube) (s : Sv) : Bool :=
  let spans := spansOf c
  decide (((openCells c s).foldl (fun n i => min (n * sizeOf_ c spans small i) (small + 1)) 1) ≤ small)

def starting (c : Context) (h : Hint) (i : Nat) (cert : Cert Landing) (subs : Subs Landing) : Walk Unit := do
  action (fun x s t => tree x (fun _ => (.ok () : Sx Unit)) true t fun y l => do
      landing c h none y s l
      if (← here).chosen && few y.cube s then modify fun t => { t with starts := t.starts + 1 })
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
              | .pick _ => pure ()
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
  action (fun x s t' => tree x free true t' fun x d => do
      let (y, a, _) ← imaged r x s s d.two
      look false y.cube fun c => lands_ c d.cells t.image.cube t.image.shape a
      inner (tree y free true d.path fun z ps => do
        look true z.cube fun c => reaches r { z with cube := c } [] (.call r.init []) ps a
        ended z)
      if (← here).chosen && few y.cube s then modify fun t => { t with starts := t.starts + 1 }
      ended y)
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
  reasons : Array String := #[]
  leaves : Array (String × Nat) := #[]
  /-- The cells of the state that can differ, those that a duty depends on, and how many each duty does. -/
  cells : Nat := 0
  live : Nat := 0
  slices : List Nat := []
  starts : Nat := 0
  untraced : Nat := 0
  /-- The audit could not follow the proof, so it does not say that states are listed. -/
  lost : Bool := false

def Report.add (r : Report) (name : String) (t : Tally) : Report :=
  { r with
    reasons := r.reasons ++ t.reasons.filter (!r.reasons.contains ·)
    leaves := r.leaves.push (name, t.leaves)
    starts := r.starts + t.starts
    untraced := r.untraced + t.untraced }

def Report.say (r : Report) (whys : List String) : Report :=
  { r with reasons := r.reasons ++ (whys.eraseDups.filter (!r.reasons.contains ·)).toArray }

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
def enumerates (root : Cube) (cells slice : List Nat) (r : Rest_) : List String :=
  let size := fun i => (cells.zip r.sizes).lookup i |>.getD (small + 1)
  let parts := fun i => match nth root.doms i with
    | some (.fin vs) => vs.any composite
    | _ => false
  let single := slice.filter (size · == 1)
  (if slice.length ≥ 2 && !single.isEmpty && slice.foldl (fun n i => min (n * size i) (small + 1)) 1 ≤ small then
    [s!"leaves no more than {small} states of the cells that it depends on"] else []) ++
  (if slice.length ≥ 3 && single.length + 1 == slice.length then
    ["leaves only one of the cells that it depends on"] else []) ++
  (if single.any (isCount root) then ["takes a number one value at a time"] else []) ++
  (if slice.length == 1 && single.any parts then ["splits the one value that it depends on into its cases"] else [])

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
  -- A claim without properties is about the steps themselves, and so about each cell that they read.
  let duties := if duties.any (·.1.name == "claim") then duties
    else read.map (fun i => (⟨"claim", none⟩, [i])) ++ duties
  let flows := fun i => runs.flatMap fun t => t.flows.getD i []
  let slices := (duties.map fun (name, goal) =>
    let slice := (liveCells flows (goal.filter cells.contains)).filter cells.contains
    (name, cells.filter slice.contains)).eraseDups
  r := { r with live := (slices.flatMap (·.2)).eraseDups.length, slices := slices.map (·.2.length) }
  let whole := cells.filter fun i => slices.any (·.2.contains i)
  for t in runs ++ frames do
    for (_, rest, what) in t.shut.toList do
      if whole.length ≥ 2 && whole.all fun i => rest.fixed &&& (1 <<< i) != 0 then
        r := r.say [s!"{what}: a branch fixes every cell that the claim depends on"]
      -- A branch in the proof of one duty is held against that duty, and one that all share against each.
      let mine := match rest.duty with
        | some d => slices.filter (·.1.is == some d)
        | none => []
      for (name, slice) in if mine.isEmpty then slices else mine do
        for why in enumerates root cells slice rest do
          r := r.say [s!"{what}: for a duty of the {name.name}, a branch {why}"]
  return (r, slices)

/-- The same for cells of their own. -/
def alone (p : Place) (t : Tally) (r : Report) : Report :=
  r.say (t.shut.toList.flatMap fun (_, rest, what) =>
    (enumerates p.root p.cells p.cells rest).map fun why => s!"{what}: a branch {why}")

def starting' (c : Context) (h : Hint) (i : Nat) (frames : List Frame) (cert : Cert Landing) (subs : Subs Landing)
    (what : String) (r : Report) : IO Report := do
  let T := tables c.base.prog h
  let mut r := r
  for (f, i) in frames.zipIdx do
    let (t, _) ← deciding T h f s!"{what} frame {i}"
    r := r.add s!"{what} frame {i}" t
  let t ← run { T, frames, what } (starting c h i cert subs)
  r := r.add what t
  if t.starts > 0 then r := { r with reasons := r.reasons.push s!"{what}: {t.starts} starts are tried one by one" }
  return r

def Parts.report (p : Parts) : IO Report := do
  let c := p.context
  let h := p.hint
  let T := tables c.base.prog h
  let root := h.room
  let cells := openCells root h.shape
  let base : Place := { T, frames := p.step.frames, root, cells }
  let mut r : Report := { cells := cells.length }
  r ← starting' c h p.place p.frames p.start p.startSubs "start" r
  let mut whole := []
  for (f, i) in p.step.frames.zipIdx do
    let (t, same) ← deciding T h f s!"frame {i}"
    r := r.add s!"frame {i}" t
    if same then whole := t :: whole
    else r := alone { base with root := f.cube, cells := openCells f.cube f.pat, what := s!"frame {i}" } t r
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
  if let some (e, h', frames, cert, subs, t) := p.edges then
    r := r.say ((hintReasons (tables e.states.base.prog h') h' []).map ("table " ++ ·))
    r ← starting' e.states h' e.place frames cert subs "table start" r
    let edge ← run { base with what := "edge" } (edging c h e.properties t)
    r := r.add "edge" edge
    runs := edge :: runs
    let n := root.doms.length
    for k in e.properties do
      let two := reads (T .steps) (twice (bare root)) [h.shape, shift n h.shape] k.pred [.var 0, .var 1]
      duties := more ⟨"claim", none⟩ (two.map (·.map fun is => (is.map (· % n)).eraseDups)) duties
  for ((q, t), i) in p.maps.zipIdx do
    let im := t.image
    let spec : Place :=
      { T := fun _ => q.table, root := im.cube, cells := openCells im.cube im.shape, what := s!"image {i}" }
    r := r.say ((skeletonReasons im.cube).map (s!"image {i}: " ++ ·))
    let next ← run spec (answering ⟨im.cube, []⟩ [im.shape] (.call q.next [.var 0]) im.next im.nextSubs)
    r := alone spec next (r.add s!"image {i}" next)
    r := r.add s!"image start {i}" (← run { T := fun _ => q.table, what := s!"image start {i}" }
      (answering nothing [] (.call q.init []) im.init im.initSubs))
    let opened ← run { T, what := s!"opened {i}" } (opening p.place q t)
    r := r.add s!"opened {i}" opened
    if opened.starts > 0 then r := r.say [s!"opened {i}: {opened.starts} starts are tried one by one"]
    let seen ← run { base with what := s!"seen {i}" } (seeing c h q t)
    let moved ← run { base with what := s!"moved {i}" } (moving c h q t)
    r := (r.add s!"seen {i}" seen).add s!"moved {i}" moved
    runs := moved :: seen :: runs
    duties := more ⟨"claim", none⟩ (reads q.table (bare root) [h.shape] q.map [.var 0]) duties
  let (r', slices) := together root duties cells runs whole r
  return r'.say (hintReasons T h slices)

end F0.V11.Sym.General

/-! ## From an audited root to its certificates

The theorems of the library say which hint and which trees the kernel has checked: they are arguments of the same
application as the checks. So they are taken from there, and not from constants with a certain name. -/

namespace F0.V11.Sym.General
open Lean Meta

/-- What a proof is, as far as the audit can tell. Only `general` gets credit. -/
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
def library (env : Environment) : NameSet := Id.run do
  let mut table : NameMap (Array Name) := {}
  for m in env.header.moduleNames, d in env.header.moduleData do table := table.insert m (d.imports.map (·.module))
  let some i := env.getModuleIdxFor? ``Tally | return {}
  let mut seen : NameSet := {}
  let mut todo := [env.header.moduleNames[i.toNat]!]
  while let m :: rest := todo do
    todo := rest
    if seen.contains m then continue
    seen := seen.insert m
    todo := ((table.find? m).getD #[]).toList ++ todo
  return seen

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

/-- The compiled value of a term is only as good as the code of what the proof defines for it. -/
def honest (lib : NameSet) (e : Expr) : MetaM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := e.getUsedConstants.toList
  while let n :: rest := todo do
    todo := rest
    if seen.contains n || reviewed env lib n then continue
    seen := seen.insert n
    let some c := env.find? n | throwError "no declaration for {n}"
    if c.isUnsafe || c.isPartial || (Compiler.getImplementedBy? env n).isSome || isExtern env n then
      throwError "the code of {n} is not its definition"
    match c with
    | .defnInfo _ | .thmInfo _ | .ctorInfo _ | .inductInfo _ | .recInfo _ => pure ()
    | _ => throwError "{n} is opaque"
    todo := c.getUsedConstantsAsSet.toList ++ todo

unsafe def evalImpl (α : Type) (type e : Expr) : MetaM α := Meta.evalExpr α type e

@[implemented_by evalImpl]
opaque evalAs (α : Type) (type e : Expr) : MetaM α

def valueOf (lib : NameSet) (α : Type) (type e : Expr) : MetaM α := do
  let e ← instantiateMVars e
  if e.hasFVar || e.hasMVar then throwError "a certificate is not closed"
  unless ← isDefEq (← inferType e) type do throwError "a certificate has another type"
  honest lib e
  evalAs α type e

def listOf (e : Expr) : Expr := mkApp (mkConst ``List [.zero]) e

section
variable (lib : NameSet)

/-- The refinement certificates, in the order of the requests. -/
partial def mapsOf (lib : NameSet) (e : Expr) : MetaM (List (Refined × MapCert)) := do
  let e ← applied lib [``Mapped.cons, ``Mapped.nil] e
  if e.isAppOf ``Mapped.nil then return []
  let arg ← arguments e
  let one := (← valueOf lib Refined (mkConst ``Refined) (← arg `r), ← valueOf lib MapCert (mkConst ``MapCert) (← arg `t))
  return one :: (← mapsOf lib (← arg `rest))

/-- The certificates of a root, from the theorem that it applies. -/
def partsOf (root : Name) : MetaM Parts := do
  let claims := [`SourceStatementV11.claim, `StepStatementV11.claim, `RefineStatementV11.claim]
  let some v := (← getConstInfo root).value? (allowOpaque := true) | throwError "{root} has no proof"
  let claim ← applied lib claims v
  let args := claim.getAppArgs
  let some last := args.back? | throwError "a claim without a proof"
  let e ← applied lib [``Sym.safe, ``Sym.safeS, ``Sym.safeR, ``Sym.safeSR] last
  let arg ← arguments e
  let landing := mkApp (mkConst ``Cert) (mkConst ``Landing)
  let subs := mkApp (mkConst ``Subs) (mkConst ``Landing)
  let frames := listOf (mkConst ``Frame)
  let p : Parts := {
    context := ← valueOf lib Context (mkConst ``Context) (← arg `c)
    place := ← valueOf lib Nat (mkConst ``Nat) (← arg `i)
    hint := ← valueOf lib Hint (mkConst ``Hint) (← arg `h)
    frames := ← valueOf lib (List Frame) frames (← arg `frames)
    start := ← valueOf lib (Cert Landing) landing (← arg `cert)
    startSubs := ← valueOf lib (Subs Landing) subs (← arg `subs)
    step := ← valueOf lib StepCert (mkConst ``StepCert) (← arg `t) }
  let edges ← if e.isAppOf ``Sym.safeS || e.isAppOf ``Sym.safeSR then
      pure (some (← valueOf lib Judged (mkConst ``Judged) (← arg `e), ← valueOf lib Hint (mkConst ``Hint) (← arg (.mkSimple "h'")),
        ← valueOf lib (List Frame) frames (← arg (.mkSimple "frames'")),
        ← valueOf lib (Cert Landing) landing (← arg (.mkSimple "cert'")),
        ← valueOf lib (Subs Landing) subs (← arg (.mkSimple "subs'")),
        ← valueOf lib EdgeCert (mkConst ``EdgeCert) (← arg `u)))
    else pure none
  let maps ← if e.isAppOf ``Sym.safeR || e.isAppOf ``Sym.safeSR then mapsOf lib (← arg `maps) else pure []
  return { p with edges, maps }

end

def Report.json (r : Report) (v : Verdict) (reasons : Array String) : Json :=
  let leaves : Nat := r.leaves.foldl (fun n (_, k) => n + k) 0
  .mkObj [("verdict", v.name), ("credit", v == .general), ("reasons", toJson reasons), ("leaves", toJson leaves),
    ("runs", .mkObj (r.leaves.toList.map fun (name, k) => (name, toJson k))), ("cells", r.cells), ("live", r.live),
    ("starts", r.starts)]

end F0.V11.Sym.General

open Lean F0029.B0.V1.Inventory

/-! ## Is the proof general?

The kernel says that the claim holds. This says how it was proved, which the claim leaves open. A proof that lists the
states in some form is as true as any other, but it says nothing about a larger model. So it keeps its verdict and gets
no credit as a general proof. Whatever the rules do not cover gets none either.

No rule looks at the name of a model, a file or a digest. -/

/-- More proofs by a list of states, or of orbits. -/
def finiteProofs : List Name := closures ++
  [`F0.V11.closedO, `F0.V11.closedO_sound, `F0.V11.closedStarts, `F0.V11.safeO, `F0.V11.closedT, `F0.V11.closedB,
   `F0.V11.closedF, `F0.V11.unclosedB, `F0.V11.unclosedF, `F0.V11.holdsT, `F0.V11.holdsF, `F0.V11.holds_of,
   `F0.V11.Compose.safeQ, `F0.V11.Specialize.safeG, `F0.V11.Specialize.safeGC, `F0.V11.Handle.safeH,
   `F0.V11.Handle.safeHC, `F0.V11.Tree.safeS, `F0.V11.Tree.safeSC, `F0.V11.Tree.safeR,
   `F0.V11.Tree.safeRC, `F0.V11.Clean, `F0.V11.CleanC, `F0.V11.startsC]

/-- The claims whose certificates are followed. Any other claim gets no credit, and so does one that is added later.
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
  let found ← Elab.Command.liftTermElabM do
    try
      let p ← partsOf (library env) root
      let r ← p.report
      pure (Except.ok r)
    catch e => pure (Except.error (← e.toMessageData.toString))
  match found with
  | .ok r => say (if r.reasons.isEmpty then .general else if r.lost then .unclassified else .enumerated) r.reasons r
  | .error why => say .unclassified #[why] {}
