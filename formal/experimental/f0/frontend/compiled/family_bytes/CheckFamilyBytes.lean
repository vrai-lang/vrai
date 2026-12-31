import Route
import CheckTemporalLoop
import BehaviorCheck
import BranchCheck
import PastCheck

/-! Experimental v3. The transport validates the snapshot and its versioned
request digest. Neither a proposed route nor a purported reply is trusted.
The byte reader and all decisions here are independent of the producer. -/
namespace F0.V11.Compiled
open Surface (Graph)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

namespace Family

inductive Kind where
  | temporal | behavior | branch | past
  deriving DecidableEq, Repr

def Kind.name : Kind → String
  | .temporal => "Temporal"
  | .behavior => "Behavior"
  | .branch => "Branch"
  | .past => "Past"

inductive Target where
  | temporal (c : TemporalContext)
  | behavior (c : BehaviorContext)
  | branch (c : BranchContext)
  | past (c : PastContext)

def Target.kind : Target → Kind
  | .temporal _ => .temporal
  | .behavior _ => .behavior
  | .branch _ => .branch
  | .past _ => .past

def Target.base : Target → RefineContext
  | .temporal c => c.refined
  | .behavior c => c.fair.whole
  | .branch c => c.older.older.refined
  | .past c => c.older.refined

-- Route handles safety and reserves steps. Extend only its explicit
-- property omissions, never a pending request, a mixed plan or an error
-- from the selected checker. Resolve the shared linear fragment once.
def selectTarget (g : Graph) (m : String) : Except String Target := do
  let hasFairness : Bool ← match Routing.route g m with
    | .ok _ => throw "state route"
    | .error (.reserved _) => throw "step route"
    | .error (.unsupported (.omittedSettings xs)) => do
      unless xs.any (·.1 == "properties") && xs.all (fun x =>
          x.1 == "properties" || x.1 == "fairness") do throw s!"omissions {repr xs}"
      pure (xs.any (·.1 == "fairness"))
    | .error (.unsupported why) => throw s!"route {repr why}"
  let w ← (readW g m).mapError (fun _ => "reader")
  let p := w.older
  let t := p.older
  unless t.refined.steps.context.constraints.isEmpty && t.refined.steps.properties.isEmpty &&
      t.refined.standings.isEmpty do throw "mixed duties"
  let [(k, asked)] := t.standings | throw "property count"
  if asked.judged then
    unless Temporal.withinLimit t k do throw "product limit"
    return .temporal t
  let b ← (readB g m).mapError (fun _ => "reader")
  let behaviorReady := (Temporal.single b.asks).isSome
  match p.judged, w.judged, behaviorReady with
  | [j], [], false =>
    -- PastCheck requires absence, even when an explicit list is empty.
    if hasFairness then throw "fairness"
    if j.at_ != k then throw "history occurrence"
    return .past p
  | [], [j], false =>
    if j.at_ != k then throw "branch occurrence"
    return .branch w
  | [], [], true =>
    if let some why := selectionError b k then throw s!"selection {repr why}"
    unless Temporal.withinLimit b.temporal k do throw "product limit"
    return .behavior b
  | [], [], false =>
    match b.asks with
    | [(_, .unsupported _)] => throw "unsupported"
    | [(_, .unfair _)] => throw "fairness"
    | _ => throw "unselected property"
  | _, _, _ => throw "ambiguous property"

-- The order and method paths are those of the composed, linked model.
-- Inline formulas have an occurrence even when they have no named method.
structure Label where
  key : String
  position : Nat
  methods : List String
  deriving DecidableEq

private def methodName : Surface.Expr → String
  | .mk (.path p) _ => String.intercalate "::" (p.segments.map (·.text))
  | .mk (.call (.mk (.path p) _) args) _ =>
    let name := String.intercalate "::" (p.segments.map (·.text))
    match args with
    | .mk _ (.mk (.path a) _) :: _ =>
      name ++ "(" ++ String.intercalate "::" (a.segments.map (·.text)) ++ ")"
    | _ => name
  | _ => ""

def labelOf (x : Surface.ModelEntry × Nat) : Label :=
  let methods := match x.1 with
    | .set _ e _ => (listOf e).map methodName
    | _ => []
  ⟨F0.Modules.key x.1, x.2, methods⟩

structure FamilyPlan where
  target : Target
  labels : List Label
  place : Occurrence

def deriveRoute (g : Graph) (m : String) : Except String FamilyPlan := do
  let target ← selectTarget g m
  let (plan, []) ← prepare g m | throw "constraints"
  let .ok (_, items) := SourceSem.entryItems plan.canonical | throw "unit"
  let .ok model := SourceSem.selectModel m items | throw "model"
  let [q] ← queries plan | throw "property count"
  return ⟨target, model.entries.zipIdx.map labelOf, q.at_⟩

def cap (lim : Limits) := min lim.budget 67108864

-- Every list element consumes at least one distinct octet. This leaves
-- space for both list spines even when the byte budget is filled exactly.
def units (lim : Limits) := 3 * cap lim

inductive Payload where
  | proof (tree : Tree) (p : Proof)
  | loop (l : Loop V)
  | behavior (e : BehaviorEvidence)
  | branch (tree : Tree) (x : Marks) (a : BranchAnswer)
  | past (e : PastMemo.Evidence)

namespace Read
open Temporal (Cursor Parse maxDepth maxDigits octet vectorOf value table)
private def readNat := Temporal.number maxDigits

-- Compare the exact expected UTF-8 at the cursor. No attacker-selected
-- string or label list is ever allocated.
private def text (expected reason : String) (c : Cursor) : Except String Cursor := do
  let (n, c) ← readNat c
  if n != expected.utf8ByteSize then throw reason
  if n > c.bytes.size - c.pos then throw "truncated"
  if n > c.left then throw "allocation"
  let mut i := c.pos
  for b in expected.toUTF8 do
    if c.bytes.data[i]? != some b then throw reason
    i := i + 1
  return { c with pos := i, left := c.left - n }

private def header (r : RequestBytes) (d : FamilyPlan) (c : Cursor) : Except String Cursor := do
  let c ← text r.model "model" c
  let c ← text r.requestId "request hash" c
  let (n, c) ← readNat c
  if n != d.labels.length then throw "duties"
  let mut cur := c
  for x in d.labels do
    let c ← text x.key "duties" cur
    let (pos, c) ← readNat c
    if pos != x.position then throw "position"
    let (count, c) ← readNat c
    if count != x.methods.length then throw "methods"
    cur := c
    for name in x.methods do cur ← text name "method" cur
  let (pos, c) ← readNat cur
  let (idx, c) ← readNat c
  if pos != d.place.position || idx != d.place.index then throw "occurrence"
  return c

-- The single allocation allowance charges each octet plus two cells per
-- vector entry (including the reverse). The state cap is independent.
private def tree : Nat → Nat → Cursor → Except String (Tree × Nat × Cursor)
  | 0, _, _ => .error "tree depth"
  | fuel + 1, left, c => do
    let (tag, c) ← octet c
    if tag == 0 then return (.leaf, left, c)
    if tag != 1 then throw "tree tag"
    if left == 0 then throw "states"
    let (l, rest, c) ← tree fuel (left - 1) c
    let (v, c) ← value maxDepth c
    let (r, rest, c) ← tree fuel rest c
    return (.node l v r, rest, c)

private def vector {α : Type} (limit : Nat) (one : Parse α) : Parse (List α) := fun c => do
  let (n, c) ← readNat c
  if n > limit then throw "entries"
  if n > c.bytes.size - c.pos then throw "truncated"
  if 2 * n > c.left then throw "allocation"
  Temporal.many one n { c with left := c.left - 2 * n } []

private def readLoop (lim : Limits) (c : Cursor) : Except String (Loop V × Cursor) := do
  let (vs, c) ← vector (min lim.maxStates lim.maxSteps) (value maxDepth) c
  let (back, c) ← readNat c
  let some l := Loop.of vs (.back back) | throw "return index"
  return (l, c)

private def readMarks : Nat → Parse Marks
  | 0, _ => .error "marks depth"
  | d + 1, c => do
    let (tag, c) ← octet c
    match tag with
    | 0 => return (.leaf, c)
    | 1 =>
      let (x, c) ← readMarks d c
      let (y, c) ← readMarks d c
      return (.two x y, c)
    | 2 =>
      let (r, c) ← Temporal.table readNat maxDepth c
      let (x, c) ← readMarks d c
      return (.ranked r x, c)
    | _ => throw "marks tag"

private def readMemo : Nat → Parse Memo
  | 0, _ => .error "memo depth"
  | d + 1, c => do
    let (tag, c) ← octet c
    if tag == 0 then return (.leaf, c)
    if tag > 2 then throw "memo tag"
    let (x, c) ← readMemo d c
    let (y, c) ← readMemo d c
    return (.node (tag == 2) x y, c)

-- A fair continuation includes its closing edge. Reserve its head
-- before admitting the stem and debit the stem before reading the tail.
private def way (lim : Limits) : Parse Way := fun c => do
  let (tag, c) ← octet c
  match tag with
  | 0 =>
    let n := min lim.maxStates lim.maxSteps
    if n == 0 then throw "entries"
    let (stem, c) ← vector (n - 1) (value maxDepth) c
    let (head, c) ← value maxDepth c
    let (tail, c) ← vector (n - 1 - stem.length) (value maxDepth) c
    return (.loop ⟨stem, head, tail⟩, c)
  | 1 =>
    let (n, c) ← readNat c
    let (v, c) ← value maxDepth c
    return (.step n v, c)
  | _ => throw "way tag"

-- Require one ordered bucket per state. Charge before descending, so
-- even a repeated state cannot buy another batch of product rows.
private def productMap {α : Type} (one : Parse α) :
    Nat → Nat → Option V → Cursor → Except String (Map α × Nat × Option V × Cursor)
  | 0, _, _, _ => .error "map depth"
  | d + 1, remaining, prev, c => do
    let (tag, c) ← octet c
    if tag == 0 then return (.leaf, remaining, prev, c)
    if tag != 1 then throw "map tag"
    if remaining == 0 then throw "product states"
    let (l, rest, prev, c) ← productMap one d (remaining - 1) prev c
    let (v, c) ← value maxDepth c
    if let some u := prev then
      unless V.cmp u v == .lt do throw "product order"
    let (a, c) ← one c
    let (r, rest, last, c) ← productMap one d rest (some v) c
    return (.node l v a r, rest, last, c)

-- The graph sets the number of bits. Reject excessive counts before
-- allocating the bucket, then check each vector before Product.arcs.
private def rows (width : Nat) : Parse (List (List Bool × Nat)) := fun c => do
  let (xs, c) ← vector (2 ^ width) (fun cur => do
    let (bs, cur) ← vector width Temporal.bit cur
    if bs.length != width then throw "product width"
    let (i, cur) ← readNat cur
    return ((bs, i), cur)) c
  let mut seen : Nat := 0
  for (bits, _) in xs do
    let index := bits.foldl (fun i b => 2 * i + b.toNat) 0
    if seen.testBit index then throw "duplicate row"
    seen := seen ||| (1 <<< index)
  return (xs, c)

private def product (d : FamilyPlan) (lim : Limits) (c : Cursor) :
    Except String ((Tree × Proof) × Cursor) := do
  let ctx ← match d.target with
    | .temporal t => pure t
    | .behavior b => pure b.temporal
    | _ => throw "family"
  let some j := ctx.at_ d.place | throw "occurrence"
  let width := (ctx.product j).bodies.length
  if width > 8 then throw "product limit"
  let (t, rest, c) ← tree maxDepth lim.maxStates c
  let count := lim.maxStates - rest
  let (ws, _, _, c) ← productMap (way lim) maxDepth count none c
  let (ns, _, _, c) ← productMap (rows width) maxDepth count none c
  let (es, c) ← vector (cap lim) Temporal.arc c
  let (dead, c) ← Temporal.emptyCert maxDepth c
  return ((t, ⟨ws, ns, es, dead⟩), c)

private def tagFamily : Nat → Except String Kind
  | 1 | 2 => .ok .temporal
  | 3 | 4 | 5 => .ok .behavior
  | 6 => .ok .branch
  | 7 | 8 | 9 => .ok .past
  | _ => .error "family tag"

private def payload (d : FamilyPlan) (tag : Nat) (lim : Limits) (c : Cursor) : Except String (Payload × Cursor) := do
  match tag with
  | 1 =>
    let ((t, p), c) ← product d lim c
    return (.proof t p, c)
  | 2 =>
    let (l, c) ← readLoop lim c
    return (.loop l, c)
  | 3 =>
    let ((t, p), c) ← product d lim c
    return (.behavior (.holds t (.whole p)), c)
  | 4 =>
    let (l, c) ← readLoop lim c
    return (.behavior (.refuted l none), c)
  | 5 =>
    let (t, _, c) ← tree maxDepth lim.maxStates c
    let (l, c) ← readLoop lim c
    return (.behavior (.refuted l (some t)), c)
  | 6 =>
    let (t, _, c) ← tree maxDepth lim.maxStates c
    let (x, c) ← readMarks maxDepth c
    let (answer, c) ← octet c
    match answer with
    | 0 => return (.branch t x .holds, c)
    | 1 =>
      let (v, c) ← value maxDepth c
      return (.branch t x (.start v), c)
    | 2 =>
      let (vs, c) ← vector (min lim.maxStates (lim.maxSteps + 1)) (value maxDepth) c
      return (.branch t x (.path vs), c)
    | _ => throw "branch answer"
  | 7 =>
    let (t, _, c) ← tree maxDepth lim.maxStates c
    let (hs, c) ← table (vectorOf (readMemo maxDepth)) maxDepth c
    return (.past (.tree t (.past hs)), c)
  | 8 =>
    let (t, _, c) ← tree maxDepth lim.maxStates c
    let (bound, c) ← readNat c
    let (left, c) ← table readNat maxDepth c
    return (.past (.tree t (.due ⟨bound, left⟩)), c)
  | 9 =>
    let (l, c) ← readLoop lim c
    let (at_, c) ← readNat c
    let (far, c) ← readNat c
    -- The final closing edge may witness the last change. Neither the
    -- trigger nor the interval can require another lap of the input.
    let n := l.stem.length + 1 + l.tail.length
    if at_ ≥ n || at_ + far > n || at_ + far > lim.maxSteps then throw "offsets"
    return (.past (.loop l ⟨at_, far⟩), c)
  | _ => throw "family tag"

-- A foreign tag is decisive even if the rest of the frame is absent.
def measured (r : RequestBytes) (d : FamilyPlan) (b : ByteArray) : Except String (Payload × Nat) := do
  let (tag, c) ← octet ⟨b, 0, units r.limits⟩
  if (← tagFamily tag) != d.target.kind then throw "family"
  let c ← header r d c
  let (e, c) ← payload d tag r.limits c
  if c.pos != b.size then throw "trailing"
  return (e, units r.limits - c.left)

def decode (r : RequestBytes) (d : FamilyPlan) (b : ByteArray) : Except String Payload :=
  (measured r d b).map Prod.fst

end Read

/-- Paths are initial first. A looping witness also includes the exact
zero-based return index, even when the last state stutters. -/
inductive Finding where
  | holds
  | loop (path : List V) (back : Nat)
  | start (state : V)
  | path (states : List V)

def Finding.ofLoop (l : Loop V) : Finding := .loop l.states l.stem.length

/-- The statement-specific indices needed to read the exact claim.
The behavior checker returns the expanded binders, vacant clauses and views.
The past checker returns the actual kind, including the deadline bound. -/
inductive Description where
  | temporal (parts : List Part)
  | behavior (lists : BehaviorStatementV11.Lists)
  | branch (asked : AskedT)
  | past (asked : AskedT) (kind : F0.V11.Kind)
  deriving DecidableEq

-- Independent of the proposed evidence. Both polarities must return the
-- very same description as the graph-selected reader.
def Target.description : Target → Option Description
  | .temporal c => (Temporal.single c.standings).map fun x => .temporal x.2
  | .behavior c => some (.behavior (behaviorLists c))
  | .branch c => (singleBranch c).map fun x => .branch x.2
  | .past c => (PastMemo.single c).map fun x => .past x.1 x.2.form.kind

/-- Each constructor carries just the corresponding existing full claim.
A refutation never implies safety beyond the family's own statement. -/
inductive Supports (g : Graph) (m : String) (k : Occurrence) : Kind → Description → Finding → Prop where
  | timeYes {ps} (h : TemporalStatementV11.Claim g m .Full [] none [] []
      [(k, .selected ps)] (.holds [k])) : Supports g m k .temporal (.temporal ps) .holds
  | timeNo {ps l} (h : TemporalStatementV11.Claim g m .Full [] none [] []
      [(k, .selected ps)] (.refuted k l)) : Supports g m k .temporal (.temporal ps) (.ofLoop l)
  | runYes {ls} (h : BehaviorStatementV11.Claim g m .Full [] none [] ls []
      (.holds [k] [])) : Supports g m k .behavior (.behavior ls) .holds
  | runNo {ls l} (h : BehaviorStatementV11.Claim g m .Full [] none [] ls []
      (.refuted k l)) : Supports g m k .behavior (.behavior ls) (.ofLoop l)
  | branchYes {a} (h : BranchStatementV11.Claim g m .Full [] none [] []
      [(k, a)] [] [k] (.holds [] [] [k])) : Supports g m k .branch (.branch a) .holds
  | branchStart {a v} (h : BranchStatementV11.Claim g m .Full [] none [] []
      [(k, a)] [] [k] (.refuted k (.start v))) : Supports g m k .branch (.branch a) (.start v)
  | branchPath {a tr} (h : BranchStatementV11.Claim g m .Full [] none [] []
      [(k, a)] [] [k] (.refuted k (.path tr))) : Supports g m k .branch (.branch a) (.path tr.reverse)
  | pastYes {a kind} (h : PastStatementV11.Claim g m .Full [] none [] []
      [(k, a)] [(k, kind)] (.holds [] [k])) : Supports g m k .past (.past a kind) .holds
  | pastNo {a kind l} (h : PastStatementV11.Claim g m .Full [] none [] []
      [(k, a)] [(k, kind)] (.refuted k l)) : Supports g m k .past (.past a kind) (.ofLoop l)

theorem Supports.exclusive {g m k tag left right result}
    (yes : Supports g m k tag left .holds) (other : Supports g m k tag right result) : result = .holds := by
  cases yes with
  | timeYes h =>
    cases other with
    | timeYes => rfl
    | timeNo v => exact False.elim (TemporalStatementV11.claim_exclusive h List.mem_cons_self v)
  | runYes h =>
    cases other with
    | runYes => rfl
    | runNo v => exact False.elim (BehaviorStatementV11.claim_exclusive h List.mem_cons_self v)
  | branchYes h =>
    cases other with
    | branchYes => rfl
    | branchStart v => exact False.elim (BranchStatementV11.claim_exclusive h List.mem_cons_self v)
    | branchPath v => exact False.elim (BranchStatementV11.claim_exclusive h List.mem_cons_self v)
  | pastYes h =>
    cases other with
    | pastYes => rfl
    | pastNo v => exact False.elim (PastStatementV11.claim_exclusive h List.mem_cons_self v)

abbrev Checked (g : Graph) (m : String) (k : Occurrence) (tag : Kind) :=
  Except Reason { result : Description × Finding // Supports g m k tag result.1 result.2 }

-- The original temporal entry accepts only its small byte format. Replay
-- the decoded v3 values with the same proof rules, without re-encoding.
private def time (g : Graph) (m : String) (k : Occurrence) (e : Payload) :
    Checked g m k .temporal :=
  match rd : readT g m with
  | .error _ => .error (.unsupported "temporal")
  | .ok c =>
    match Temporal.single c.standings with
    | none => .error (.unsupported "selection")
    | some (place, ps) =>
      if place != k then .error (.invalid "occurrence")
      else if free : (c.refined.steps.context.constraints.isEmpty &&
          c.refined.steps.properties.isEmpty && c.refined.refined.isEmpty &&
          !c.base.starts.isEmpty) = true then
        have b : BoundT g m c.base.scope c := ⟨rd, rfl⟩
        match e with
        | .proof t p =>
          if desc : TemporalStatementV11.describes g m .Full [] none [] [(k, .selected ps)]
              c.base.scope (.holds [k]) = true then
            if starts : c.base.starts.all t.has = true then
              if body : clean c.base t t = true then
                if refs : (opensAll c.refined && t.every (goodR c.refined t)) = true then
                  if !Temporal.withinLimit c k then .error (.exhausted "product limit")
                  else if ok : proves c k t p = true then
                    .ok ⟨(.temporal ps, .holds), by
                      simp only [Bool.and_eq_true, List.isEmpty_iff] at free refs
                      have h := TemporalStatementV11.claim desc
                        (closedT b free.1.1 starts body refs.1 refs.2 ok)
                      rw [(TemporalStatementV11.recover_full h).2] at h
                      exact .timeYes h⟩
                  else .error (.invalid "product")
                else .error (.invalid "refinement")
              else .error (.invalid "closure")
            else .error (.invalid "initial coverage")
          else .error (.unsupported "scope")
        | .loop l =>
          if desc : TemporalStatementV11.describes g m .Full [] none [] [(k, .selected ps)]
              c.base.scope (.refuted k l) = true then
            if ok : brokenT c k l = true then
              .ok ⟨(.temporal ps, .ofLoop l), by
                have h := TemporalStatementV11.claim desc (violationT b ok)
                rw [(TemporalStatementV11.recover_full h).2] at h
                exact .timeNo h⟩
            else .error (.invalid (Temporal.loopFailure c k l))
          else .error (.unsupported "scope")
        | _ => .error (.invalid "family")
      else .error (.unsupported "base duties")

private def runFinding : BehaviorEvidence → Finding
  | .holds .. => .holds
  | .refuted l _ => .ofLoop l

private def behavior (g : Graph) (m : String) (k : Occurrence) (limit : Nat)
    (e : BehaviorEvidence) : Checked g m k .behavior :=
  match h : checkBehavior g m k limit e with
  | .refused .limit => .error (.exhausted "states")
  | .refused why => .error (.invalid (reprStr why))
  | .accepted ls _ =>
    .ok ⟨(.behavior ls, runFinding e), by
      obtain ⟨claim, rfl, _⟩ := checkBehavior_sound h
      cases e with
      | holds => exact .runYes claim
      | refuted => exact .runNo claim⟩

private def branchFinding : BranchAnswer → Finding
  | .holds => .holds
  | .start v => .start v
  | .path tr => .path tr.reverse

private def branch (g : Graph) (m : String) (k : Occurrence) (limit : Nat)
    (t : Tree) (x : Marks) (a : BranchAnswer) : Checked g m k .branch :=
  match h : checkBranch g m limit k t x a with
  | .refused .limit => .error (.exhausted "marks")
  | .refused why => .error (.invalid (reprStr why))
  | .accepted _ asked _ =>
    .ok ⟨(.branch asked, branchFinding a), by
      obtain ⟨claim, same, ans, _⟩ := checkBranch_sound h
      rw [← same, ans] at claim
      cases a with
      | holds => exact .branchYes claim
      | start => exact .branchStart claim
      | path => exact .branchPath claim⟩

private def pastFinding : PastMemo.Evidence → Finding
  | .tree .. => .holds
  | .loop l _ => .ofLoop l

private def past (g : Graph) (m : String) (k : Occurrence) (limit : Nat)
    (e : PastMemo.Evidence) : Checked g m k .past :=
  match h : PastMemo.checkPast g m limit k e with
  | .refused .limit => .error (.exhausted "memo")
  | .refused why => .error (.invalid (reprStr why))
  | .accepted _ asked kind _ =>
    .ok ⟨(.past asked kind, pastFinding e), by
      obtain ⟨claim, same, ans, _⟩ := PastMemo.checkPast_sound h
      rw [ans, ← same] at claim
      cases e with
      | tree => exact .pastYes claim
      | loop => exact .pastNo claim⟩

def verify (g : Graph) (m : String) (k : Occurrence) (lim : Limits) :
    (tag : Kind) → Payload → Checked g m k tag
  | .temporal, e => time g m k e
  | .behavior, .behavior e => behavior g m k lim.maxStates e
  | .branch, .branch t x a => branch g m k (cap lim + 1) t x a
  | .past, .past e => past g m k (cap lim + 1) e
  | _, _ => .error (.invalid "family")

def readReason (s : String) : Reason :=
  if s.endsWith "depth" || ["states", "product states", "product limit", "offsets", "entries", "allocation", "integer width",
      "length"].contains s then .exhausted s else .invalid s

def routeReason (s : String) : Reason :=
  if s == "product limit" then .exhausted s else .unsupported s

end Family

open _root_.F0.V11.Compiled.Family

structure FamilyReply where private mk ::
  schemaVersion : Nat
  requestId : String
  model : String
  statement : String
  scope : Scope
  labels : List Label
  duties : List Duty
  place : Occurrence
  description : Description
  finding : Finding

def FamilyReply.expanded (o : FamilyReply) : Option BehaviorStatementV11.Lists :=
  match o.description with
  | .behavior ls => some ls
  | _ => none

def FamilyReply.failedSlot (o : FamilyReply) : Option Nat :=
  match o.finding with
  | .holds => none
  | _ => some o.place.index

def checkFamilyBytes (r : RequestBytes) (g : Graph) (bytes : ByteArray) :
    Except Reason FamilyReply :=
  if r.schemaVersion ≠ 3 then .error (.unsupported "version")
  else if matchesGraph r g = false then .error (.invalid "graph identity")
  else if bytes.size > cap r.limits then .error (.exhausted "proposal bytes")
  else match deriveRoute g r.model with
    | .error why => .error (routeReason why)
    | .ok d => match Read.decode r d bytes with
      | .error why => .error (readReason why)
      | .ok e => match verify g r.model d.place r.limits d.target.kind e with
        | .error why => .error why
        | .ok f =>
          if d.target.description = some f.val.1 then
            .ok ⟨r.schemaVersion, r.requestId, r.model,
              d.target.kind.name ++ "StatementV11.Claim", .full, d.labels,
              dutiesOf d.target.base.steps.context.base, d.place, f.val.1, f.val.2⟩
          else .error (.invalid "description")

structure FamilyResult (r : RequestBytes) (g : Graph) (b : ByteArray) (o : FamilyReply)
    (d : FamilyPlan) (e : Payload) : Prop where
  version : r.schemaVersion = 3
  binding : matchesGraph r g = true
  budget : b.size ≤ min r.limits.budget 67108864
  route : deriveRoute g r.model = .ok d
  decoded : Read.decode r d b = .ok e
  schema : o.schemaVersion = r.schemaVersion
  request : o.requestId = r.requestId
  model : o.model = r.model
  statement : o.statement = d.target.kind.name ++ "StatementV11.Claim"
  scope : o.scope = .full
  labels : o.labels = d.labels
  duties : o.duties = dutiesOf d.target.base.steps.context.base
  place : o.place = d.place
  description : d.target.description = some o.description
  checked : ∃ f, verify g r.model d.place r.limits d.target.kind e = .ok f ∧
    f.val = (o.description, o.finding)
  claim : Supports g r.model d.place d.target.kind o.description o.finding

theorem checkFamilyBytes_sound (spec : Translation) (r : RequestBytes) (g : Graph)
    (b : ByteArray) (o : FamilyReply) (faithful : FaithfulExport spec r g)
    (ok : checkFamilyBytes r g b = .ok o) :
    FaithfulExport spec r g ∧ ∃ d e, FamilyResult r g b o d e := by
  unfold checkFamilyBytes at ok
  split at ok <;> try contradiction
  rename_i ver
  split at ok <;> try contradiction
  rename_i graph
  split at ok <;> try contradiction
  rename_i size
  split at ok <;> try contradiction
  rename_i d route
  split at ok <;> try contradiction
  rename_i e decoded
  split at ok <;> try contradiction
  rename_i f checked
  split at ok <;> try contradiction
  rename_i desc
  cases ok
  exact ⟨faithful, d, e, Decidable.of_not_not ver, by simpa using graph,
    Nat.le_of_not_gt size, route, decoded, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, desc,
    ⟨f, checked, rfl⟩, f.property⟩

theorem checkFamilyBytes_exclusive {spec r g h b q o other}
    (faithful : FaithfulExport spec r g) (same : FaithfulExport spec r h)
    (ok : checkFamilyBytes r g b = .ok o) (ok' : checkFamilyBytes r h q = .ok other) :
    g = h ∧ o.schemaVersion = other.schemaVersion ∧ o.requestId = other.requestId ∧
    o.model = other.model ∧ o.statement = other.statement ∧ o.scope = other.scope ∧
    o.labels = other.labels ∧ o.duties = other.duties ∧ o.place = other.place ∧
    o.description = other.description ∧ o.failedSlot = other.failedSlot ∧
    (o.finding = .holds ↔ other.finding = .holds) := by
  have eq : g = h := Option.some.inj (faithful.2.1.symm.trans same.2.1)
  subst h
  obtain ⟨_, d, _, left⟩ := checkFamilyBytes_sound _ _ _ _ _ faithful ok
  obtain ⟨_, d', _, right⟩ := checkFamilyBytes_sound _ _ _ _ _ same ok'
  have eq := Except.ok.inj (left.route.symm.trans right.route)
  subst d'
  have a := left.claim
  have b' := right.claim
  have answer : o.finding = .holds ↔ other.finding = .holds := by
    constructor
    · intro yes
      rw [yes] at a
      exact a.exclusive b'
    · intro yes
      rw [yes] at b'
      exact b'.exclusive a
  have place := left.place.trans right.place.symm
  refine ⟨rfl, left.schema.trans right.schema.symm, left.request.trans right.request.symm,
    left.model.trans right.model.symm, left.statement.trans right.statement.symm,
    left.scope.trans right.scope.symm, left.labels.trans right.labels.symm,
    left.duties.trans right.duties.symm, place,
    Option.some.inj (left.description.symm.trans right.description), ?_, answer⟩
  unfold FamilyReply.failedSlot
  rw [place]
  cases x : o.finding <;> cases y : other.finding <;> first | rfl | simp [x, y] at answer

end F0.V11.Compiled
