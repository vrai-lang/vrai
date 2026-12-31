import StepBehavior

/-! Share the evaluation of the concrete graph across products. The table
is constructed here from the original program. Even a malformed tree or
a product mentioning an extra state cannot change the function it caches. -/

namespace F0.V11.Compiled.DutyCheck
open StepBehavior
open SourceSem (Res Failure)
open Surface (Graph)

set_option maxHeartbeats 2000000

def tabulate {α : Type} (f : V → α) : Tree → Map α
  | .leaf => .leaf
  | .node l v r => .node (tabulate f l) v (f v) (tabulate f r)

theorem found {α : Type} (f : V → α) (v : V) {x : α} {t : Tree}
    (h : (tabulate f t).find v = some x) : x = f v := by
  induction t with
  | leaf => contradiction
  | node l w r ihl ihr =>
    simp only [tabulate, Map.find] at h
    split at h
    · exact ihl h
    · rename_i e
      cases cmp_eq.mp e
      exact (Option.some.inj h).symm
    · exact ihr h

-- Pass the built table as a strict argument. Keeping tabulate inside a
-- function returning a function can move it into the per-key call.
def memo {α : Type} (table : Map α) (f : V → α) (v : V) : α :=
  match table.find v with
  | some x => x
  | none => f v

theorem memo_eq {α : Type} (t : Tree) (f : V → α) : memo (tabulate f t) f = f := by
  funext v
  change (match (tabulate f t).find v with | some y => y | none => f v) = f v
  split
  · exact found f v (by assumption)
  · rfl

-- Equality of the actual trees, including loop positions and step ranks.
def sameWay : Way → Way → Bool
  | .loop a, .loop b => decide (a = b)
  | .step m v, .step n w => decide (m = n ∧ v = w)
  | _, _ => false

theorem sameWay_eq {a b} (h : sameWay a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [sameWay]

def sameWays : Map Way → Map Way → Bool
  | .leaf, .leaf => true
  | .node l v a r, .node m w b s =>
    decide (v = w) && sameWay a b && sameWays l m && sameWays r s
  | _, _ => false

theorem sameWays_eq {a b} (h : sameWays a b = true) : a = b := by
  induction a generalizing b with
  | leaf => cases b <;> first | rfl | contradiction
  | node l v x r ihl ihr =>
    cases b with
    | leaf => contradiction
    | node m w y s =>
      simp only [sameWays, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hv, hx⟩, hl⟩, hr⟩ := h
      rw [hv, sameWay_eq hx, ihl hl, ihr hr]

abbrev Look := V → Res (List V × Option Failure)
abbrev Rows := V → List (V × List Nat)

def raw (look : Look) (v : V) : List V :=
  match look v with | .ok (ws, _) => ws | _ => []

def marked (look : Look) (f : Fairness) (v : V) : List (V × List Nat) :=
  (v :: raw look v).map fun w => (w, fairMarks f v w 0 f.clauses)

def available (f : Fairness) (v : V) : Bool :=
  f.clauses.all fun k => isOk (f.changes k v)

-- Evaluate each clause once at the source, including a fault or gap.
-- Idle, taken and answered are projections of the same result.
def marksFrom (w : V) : Nat → List (Bool × Res (List V)) → List Nat
  | _, [] => []
  | n, (strong, result) :: rest =>
    let idle := match result with | .ok [] => true | _ => false
    let took := match result with | .ok ws => mem w ws | _ => false
    (match strong with
      | false => if idle || took then [n] else []
      | true => (if idle then [n] else []) ++ if took then [n + 1] else []) ++
      marksFrom w (n + 2) rest

theorem marksFrom_eq (f : Fairness) (v w : V) (n : Nat) (ks : List Clause) :
    marksFrom w n (ks.map fun k => (k.strong, f.changes k v)) = fairMarks f v w n ks := by
  induction ks generalizing n with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map, marksFrom, ih, fairMarks]
    all_goals rfl

def observe (look : Look) (f : Fairness) (v : V) : List (V × List Nat) × Bool :=
  let results := f.clauses.map fun k => (k.strong, f.changes k v)
  ((v :: raw look v).map fun w => (w, marksFrom w 0 results), results.all fun a => isOk a.2)

theorem observe_eq (look : Look) (f : Fairness) (v : V) :
    observe look f v = (marked look f v, available f v) := by
  simp only [observe, marksFrom_eq, marked, available, List.all_map, Function.comp_def]

def continued (look : Look) (c : TemporalContext) (t : Tree) (ws : Map Way) : Bool :=
  (t.every fun v => (ws.find v).isSome) &&
    ws.toList.all fun x => leads c ws x.1 x.2 (raw look x.1)

-- The normal producer shares one continuation map. For other proposals
-- a different map must earn its own closure, just as in the original.
def remember (f : Map Way → Bool) (first : Map Way) (answer : Bool) (ws : Map Way) : Bool :=
  if sameWays first ws then answer else f ws

theorem remember_eq (f : Map Way → Bool) (first : Map Way) : remember f first (f first) = f := by
  funext ws
  change (if sameWays first ws then f first else f ws) = _
  split
  · exact congrArg f (sameWays_eq (by assumption))
  · rfl

structure Shared where
  look : Look
  rows : Rows
  fair : V → Bool
  closesAt : Map Way → Bool

def direct (c : TemporalContext) (t : Tree) : Shared :=
  ⟨c.base.look, marked c.base.look c.fairness, available c.fairness, closes c t⟩

def share (c : TemporalContext) (t : Tree) (first : Map Way) : Shared :=
  let look := memo (tabulate c.base.look t) c.base.look
  let row := observe look c.fairness
  let rows := memo (tabulate row t) row
  let follow := continued look c t
  ⟨look, (fun v => (rows v).1), (fun v => (rows v).2),
    remember follow first (follow first)⟩

theorem share_eq (c : TemporalContext) (t : Tree) (first : Map Way) :
    share c t first = direct c t := by
  simp only [share, memo_eq, remember_eq, observe_eq]
  all_goals rfl

def target (x : Product) (ns : Nodes) (v : V) (bs : List Bool) (i : Nat)
    (entry : V × List Nat) : Option (List Arc) :=
  let marks := entry.2 ++ bodyMarks (x.values · v) x.bodies bs
    (2 * x.context.fairness.clauses.length) x.bodies
  joined (((vectors x.bodies.length).filter fun cs =>
      carries (x.values · v) x.bodies bs cs && viable (x.values · entry.1) x.bodies cs).map fun cs =>
    (ns.number entry.1 cs).map fun k => [⟨i, k, marks⟩])

def arcs (d : Shared) (x : Product) (ns : Nodes) : Option (List Arc) :=
  joined (ns.toList.flatMap fun (v, rows) => rows.flatMap fun (bs, i) =>
    (d.rows v).map (target x ns v bs i))

theorem arcs_eq (c : TemporalContext) (t : Tree) (j : JudgedT) (ns : Nodes) :
    arcs (direct c t) (c.product j) ns = (c.product j).arcs ns := by
  simp only [arcs, direct, marked, List.map_map, Function.comp_def]
  all_goals rfl

def answers (d : Shared) (j : JudgedT) (v : V) : Bool :=
  (j.form.atoms.all fun i => isOk (j.truth i v)) && d.fair v

-- Only the atom indices of this conjunct are precomputed. Keep the
-- original reader on a miss, just as for states outside the cover.
def pick (read : Nat → Bool) (i : Nat) : List (Nat × Bool) → Bool
  | [] => read i
  | (a, b) :: rest => if i = a then b else pick read i rest

theorem pick_eq (read : Nat → Bool) (i : Nat) (atoms : List Nat) :
    pick read i (atoms.map fun a => (a, read a)) = read i := by
  induction atoms with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map, pick, ih]
    split
    · exact congrArg read (Eq.symm (by assumption))
    · rfl

def evaluated (c : TemporalContext) (j : JudgedT) (t : Tree) : Product :=
  let atState := fun v => j.form.atoms.map fun i => (i, j.reads i v)
  let values := memo (tabulate atState t) atState
  { c.product j with values := fun i v => pick (j.reads · v) i (values v) }

theorem evaluated_eq (c : TemporalContext) (j : JudgedT) (t : Tree) :
    evaluated c j t = c.product j := by
  simp only [evaluated, memo_eq, pick_eq]
  all_goals rfl

def part (d : Shared) (c : TemporalContext) (k : Occurrence) (t : Tree) (p : Proof) : Bool :=
  match c.at_ k with
  | none => false
  | some j =>
    let x := evaluated c j t
    t.every (answers d j) && d.closesAt p.ways && x.begins p.nodes j.form.plain &&
      decide (arcs d x p.nodes = some p.arcs) && Empty.check x.conds p.empty p.arcs

theorem part_eq (c : TemporalContext) (t : Tree) (k : Occurrence) (p : Proof) :
    part (direct c t) c k t p = proves c k t p := by
  unfold part proves
  cases c.at_ k with
  | none => rfl
  | some j =>
    simp only [evaluated_eq, arcs_eq]
    all_goals rfl

def parts (d : Shared) (c : TemporalContext) (j : JudgedT) (t : Tree) :
    List (Form Nat) → List Proof → Bool
  | [], [] => true
  | f :: fs, p :: ps => part d (onePart c j f) j.at_ t p && parts d c j t fs ps
  | _, _ => false

theorem parts_eq (c : TemporalContext) (t : Tree) (j : JudgedT) (fs : List (Form Nat)) (ps : List Proof) :
    parts (direct c t) c j t fs ps = checkParts c j t fs ps := by
  induction fs generalizing ps with
  | nil => cases ps <;> rfl
  | cons f fs ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      have one : direct c t = direct (onePart c j f) t := by rfl
      simp only [parts, checkParts, ih]
      exact congrArg (fun b => b && checkParts c j t fs ps)
        (show part (direct c t) (onePart c j f) j.at_ t p = _ by
          rw [one, part_eq])

def product (d : Shared) (c : TemporalContext) (k : Occurrence) (t : Tree) : Products → Bool
  | .whole p => part d c k t p
  | .parts [] => false
  | .parts (p :: ps) => match c.at_ k with
    | none => false
    | some j => t.every (answers d j) && d.closesAt p.ways &&
        parts d c j t j.form.conjuncts (p :: ps)

theorem product_eq (c : TemporalContext) (t : Tree) (k : Occurrence) (ps : Products) :
    product (direct c t) c k t ps = provesB c k t ps := by
  cases ps with
  | whole p => exact part_eq c t k p
  | parts ps =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp only [product, provesB, parts_eq]
      all_goals rfl

-- A failed product can use the same checked continuation result for
-- classification. A different way map is still checked independently.
def diagnose (d : Shared) : Products → Reason
  | .parts [] => .product
  | .whole p | .parts (p :: _) => if d.closesAt p.ways then .product else .continuation

theorem diagnose_eq (c : TemporalContext) (t : Tree) (ps : Products) :
    diagnose (direct c t) ps = productError c t ps := by
  cases ps with
  | whole => rfl
  | parts ps => cases ps <;> rfl

def replayWith (d : Shared) (c : TemporalContext) (t : Tree) :
    List Occurrence → List (Occurrence × Products) → Option Reason
  | [], [] => none
  | [], _ :: _ => some .extra
  | _ :: _, [] => some .missing
  | k :: ks, (l, p) :: ps =>
    if k = l then
      if product d c k t p then replayWith d c t ks ps else some (diagnose d p)
    else some .order

theorem replay_eq (c : TemporalContext) (t : Tree) (ks : List Occurrence)
    (ps : List (Occurrence × Products)) :
    replayWith (direct c t) c t ks ps = replay c t ks ps := by
  induction ks generalizing ps with
  | nil => cases ps <;> rfl
  | cons k ks ih =>
    cases ps with
    | nil => rfl
    | cons a ps => cases a; simp only [replayWith, replay, product_eq, diagnose_eq, ih]

def firstWays : List (Occurrence × Products) → Map Way
  | (_, .whole p) :: _ | (_, .parts (p :: _)) :: _ => p.ways
  | _ => .leaf

def closed (d : Shared) (t : Tree) (v : V) : Bool :=
  match d.look v with | .ok (ws, none) => ws.all t.has | _ => false

def held (d : Shared) (s : StepContext) (v : V) : Bool :=
  match d.look v with | .ok (ws, _) => ws.all (s.keeps v) | _ => false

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
    else
    let d := share c.temporal t (firstWays e.products)
    if t.every (closed d t) = false then .error .closure
    else if (c.refined.steps.properties.isEmpty || t.every (held d c.refined.steps)) = false then .error .edge
    else if (opensAll c.fair.whole && t.every (goodR c.fair.whole t)) = false then .error .refinement
    else match replayWith d c.temporal t r.keys e.products with
      | none => .ok r
      | some why => .error why

def check (g : Graph) (m : String) (e : Evidence) : Except Reason Result :=
  match readB g m with
  | .error _ => .error .reader
  | .ok c => checkRead g m c e

theorem checkRead_eq (g : Graph) (m : String) (c : BehaviorContext) (e : Evidence) :
    checkRead g m c e = StepBehavior.checkRead g m c e := by
  simp only [checkRead, StepBehavior.checkRead, share_eq, replay_eq]
  all_goals rfl

theorem check_eq (g : Graph) (m : String) (e : Evidence) :
    check g m e = StepBehavior.check g m e := by
  unfold check StepBehavior.check
  cases readB g m with
  | error => rfl
  | ok c => exact checkRead_eq g m c e

theorem check_sound {g m e r} (ok : check g m e = .ok r) :
    BehaviorStatementV11.Claim g m .Full [] r.steps [] r.lists [] (.holds r.keys []) := by
  rw [check_eq] at ok
  exact StepBehavior.check_sound ok

end F0.V11.Compiled.DutyCheck
