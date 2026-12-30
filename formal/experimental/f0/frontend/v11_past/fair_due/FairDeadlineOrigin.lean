import FairDeadlineStatementV11
import DueOrigin

/-! F0030, experimental. The input boundary is the parser graph (F0019).
No certificate, proposed query, function number or fairness table is an input
to the reader. The graph includes the file identity and the actual bodies. -/

namespace FairDeadlineStatementV11
open Surface F0.V11

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Origin

/-- Intersect the item grammar before any linking or specialization. -/
def localItem (items : List Item) : Item → Bool
  | .struct s => s.typeParams.isEmpty && s.derived.all (·.typeParams.isEmpty)
  | .model _ => true
  | .fn f => f.typeParams.isEmpty
  | .impl i =>
    i.traitPath.isNone && i.traitArgs.isEmpty && i.bounds.isEmpty &&
    i.typeParams.isEmpty && i.tyArgs.isEmpty && i.items.all (·.typeParams.isEmpty) &&
    (items.filter fun | .struct s => s.name.text == i.ty.text | _ => false).length == 1
  | _ => false

/-- Only explicit functions and inherent methods can be named. Keep actions
in the lookup too, so a collision cannot masquerade as a unique function. -/
def declarations (items : List Item) : List Callable :=
  items.flatMap fun
    | .fn f => [⟨"", f⟩]
    | .impl i => i.items.map fun f => ⟨i.ty.text, f⟩
    | _ => []

abbrev Location := Nat × Nat

def loc (s : Span) : Location := (s.lo, s.hi)

/-- A unique declaration in the one bound file. Positions alone cannot
distinguish declarations in a malformed graph. -/
structure Identity where
  owner : String
  name : String
  span : Location
  deriving DecidableEq

def identity (c : Callable) : Identity :=
  ⟨c.owner, c.item.name.text, loc c.item.span⟩

def uniqueDeclaration (fs : List Callable) (p : Path) : Option Callable := do
  let (owner, name) ← pathTo p
  guard (!p.segments.any (·.text.isEmpty))
  let [c] := fs.filter (fun c => c.owner == owner && c.item.name.text == name) | none
  guard (c.item.kind == .fn && c.item.typeParams.isEmpty)
  return c

/-- The signature's state type is checked by predicateAt in the actual scene. -/
def atom (fs : List Callable) (e : Expr) : Option Identity := do
  let .mk (.path p) _ := e | none
  let c ← uniqueDeclaration fs p
  guard (SourceSem.typeName? c.item.ret == some "Bool")
  match c.item.selfParam, c.item.params with
  | some _, [] | none, [_] => return identity c
  | _, _ => none

structure Shape where
  entry : Location
  definition : Option Identity
  wrapper : Location
  call : Location
  k : Nat
  trigger : Identity
  goal : Identity
  deriving DecidableEq

def Shape.name (s : Shape) : String :=
  match s.definition with
  | none => "property 1"
  | some d => if d.owner.isEmpty then d.name else d.owner ++ "::" ++ d.name

/-- Open at most one definition. Neither this step nor the argument reader
strips blocks. In particular, an equal lowered branch tree is insufficient. -/
def body (fs : List Callable) : Expr → Option (Option Identity × Expr)
  | e@(.mk (.within ..) _) => some (none, e)
  | .mk (.path p) _ => do
    let c ← uniqueDeclaration fs p
    guard (c.item.params.isEmpty && c.item.selfParam.isNone &&
      SourceSem.typeName? c.item.ret == some "Temporal")
    let .mk [] tail _ := c.item.body | none
    return (some (identity c), tail)
  | _ => none

def shape (fs : List Callable) (e : Expr) : Option Shape := do
  let .mk _ entry := e
  let (named, root) ← body fs e
  let .mk (.within k (.mk [] tail _)) wrapper := root | none
  guard (k < 4294967296)
  let .mk (.call (.mk (.path ⟨[op], _⟩) _) [.mk none a, .mk none b]) call := tail | none
  guard (op.text == "leads_to")
  let p ← atom fs a
  let q ← atom fs b
  guard (p ≠ q)
  return ⟨loc entry, named, loc wrapper, loc call, k, p, q⟩

/-- Includes the original writer of *each* setting. An override retains the
canonical slot number but changes its writer, even at an identical formula. -/
structure Written where
  settings : List F0.Models.Slot
  writer : F0.Models.Origin
  query : Query
  site : Shape

def supportedSetting (s : F0.Models.Slot) : Bool :=
  !isFilter s.entry && !sets ["symmetry", "view", "changes_view"] s.entry

def written (g : Graph) (m : String) : Option Written := do
  -- compose requires exactly one file, unique models, an acyclic chain
  -- through the selected model and unique keys at every level.
  let c ← (F0.Models.compose g m .rust).toOption
  let items := c.file.ast.items
  guard (c.file.path == g.entry && !g.entry.isEmpty && items.all (localItem items))
  let models := items.filterMap fun | .model x => some x.name.text | _ => none
  guard (models == g.models && (g.lowered.filter (·.1 == m)) == [(m, none)])
  guard (c.slots.all supportedSetting)
  let [(slot, pos)] := c.slots.zipIdx.filter (fun x => sets ["properties"] x.1.entry) | none
  let .set _ (.mk (.seq [e]) _) _ := slot.entry | none
  let site ← shape (declarations items) e
  return ⟨c.slots, slot.origin, ⟨⟨pos, 0⟩, e⟩, site⟩

/-- Check the linked spelling and declaration locations against the original
file, then check the actual typed slots in operand order. -/
def agrees (w : Written) (env : Env) (state : Nat) (q : Query) (s : DueOrigin.Site)
    (k p r : Nat) : Bool :=
  let slot := fun (e : Expr) (i : Nat) => match e with
    | .mk (.path path) span => (predicateAt env state path span).toOption == some i
    | _ => false
  decide (q.at_ = w.query.at_) &&
    decide (shape (env.funcs ++ env.acts) q.written = some w.site) &&
    loc s.wrapper == w.site.wrapper && loc s.call == w.site.call &&
    k == w.site.k && k == s.limit.val && slot s.left p && slot s.right r

def supported (plan : F0.Loading.Plan) (c : TemporalContext) (x : Expansion) : Bool :=
  (RefineStatementV11.retained plan c.refined.standings []).all
    (fun s => s.1 == "properties" || s.1 == "fairness") &&
  decide (c.base.scope = coverageOf plan) &&
  c.refined.standings.all (fun s => decide (s.2 = .selected)) &&
  c.refined.steps.context.constraints.isEmpty && !c.base.starts.isEmpty &&
  !x.written.isEmpty && !x.instances.isEmpty && x.vacant.isEmpty

end Origin

structure Reading where
  written : Origin.Written
  query : Query
  input : Input

/-- Keep the actual singleton Query. The old fairness reader may fail on
binders. Only the full expansion supplies the checking context. -/
def readDeadline (g : Graph) (m : String) : Option Reading :=
  match Origin.written g m, prepare g m, readT g m with
  | some w, .ok (plan, []), .ok c =>
    match queries plan, scene plan m, leftOut plan "fairness" with
    | .ok [q], .ok (env, defs, owner), .ok (some setting) =>
      match declAt env owner, DueOrigin.origin env q with
      | some state, some s =>
        match expansionOf env defs state (some setting), judgedOfP env defs state q with
        | .ok x, .ok ⟨pos, table, .within k (.atom p) (.atom r)⟩ =>
          if Origin.agrees w env state q s k p r && Origin.supported plan c x then
            some ⟨w, q, ⟨c, x, pos, w.site.name, table, k, p, r⟩⟩
          else none
        | _, _ => none
      | _, _ => none
    | _, _, _ => none
  | _, _, _ => none

/-- The judgment here is literally Input.property, including its table.
The scan and the expansion refer to the same scene as that judgment. -/
theorem source {g m y} (h : readDeadline g m = some y) :
    Origin.written g m = some y.written ∧ readT g m = .ok y.input.older ∧
    ∃ plan env defs owner state setting s,
      prepare g m = .ok (plan, []) ∧ plan.source = g ∧ queries plan = .ok [y.query] ∧
      scene plan m = .ok (env, defs, owner) ∧ declAt env owner = some state ∧
      leftOut plan "fairness" = .ok (some setting) ∧
      y.input.expansion.Reads env state (some setting) ∧
      DueOrigin.origin env y.query = some s ∧
      DueOrigin.Spine env .root elabFuel y.query.written s ∧
      judgedOfP env defs state y.query = .ok y.input.property ∧
      y.input.property.Reads env state y.query ∧ y.input.place = y.query.at_ ∧
      Origin.agrees y.written env state y.query s y.input.k y.input.p y.input.q = true ∧
      Origin.supported plan y.input.older y.input.expansion = true := by
  unfold readDeadline at h
  split at h <;> try contradiction
  rename_i w plan c raw prepared older
  split at h <;> try contradiction
  rename_i q env defs owner setting asked seen fair
  split at h <;> try contradiction
  rename_i state s found scanned
  split at h <;> try contradiction
  rename_i x pos table k p r expanded judged
  split at h <;> try contradiction
  rename_i allowed
  cases h
  have types := (scene_reads seen).2
  have spine := DueOrigin.origin_reads scanned types judged
  obtain ⟨same, scope⟩ := Bool.and_eq_true _ _ |>.mp allowed
  exact ⟨raw, older, plan, env, defs, owner, state, setting, s, prepared, prepare_source prepared,
    asked, seen, found, fair, expansionOf_reads types expanded, scanned, spine.1, judged,
    judgedOfP_reads types judged, spine.2.1, same, scope⟩

/-- The source fixes both programs through readS. With no step setting
the table is literally the base. A selected predicate needs extra link
roots, so in that case readS binds the enriched table, not an arbitrary
program supplied by the proof. -/
theorem source_programs {g m y} (h : readDeadline g m = some y) :
    readR g m .finite = .ok y.input.context.refined ∧
    readS g m = .ok y.input.context.refined.steps ∧
    readC g m = .ok y.input.context.refined.steps.context ∧
    (StepFree g m → y.input.context.refined.steps.table = y.input.context.base) := by
  have refined := (readT_parts (source h).2.1).1
  have steps := readR_steps refined
  have states := readS_context steps
  refine ⟨refined, steps, states, ?_⟩
  intro free
  exact congrArg StepContext.table (Except.ok.inj (steps.symm.trans (readS_free free states)))

/-- Only a successful ordinary result or a prefix with no back edge can be
represented. The lasso extending the exact history belongs to the proof. -/
inductive Ordinary where
  | holds
  | refuted (place : Occurrence) (history : List V) (t far : Nat)
  deriving DecidableEq

def Outcome.ordinary (place : Occurrence) : Outcome → Ordinary
  | .holds => .holds
  | .refuted history t far _ => .refuted place history t far

structure Selection where
  model : String
  cap : Nat
  work : Nat
  ordinary : Ordinary
  deriving DecidableEq

/-- Exact equality binds the immutable semantic Request together with its
source and selection. The full graph retains the named body and the original
actions. Expansion retains the linked action bodies, first slot and ordered
instances including their strengths and binder values. -/
structure BoundRequest where
  graph : Graph
  selection : Selection
  written : Origin.Written
  query : Query
  semantic : Request
  /-- Includes the exact standings, diagnostic policy, scope, base and step table. -/
  refined : RefineContext
  table : Prog
  expansion : Expansion

def Reading.bind (y : Reading) (g : Graph) (s : Selection) : BoundRequest :=
  ⟨g, s, y.written, y.query, y.input.request, y.input.context.refined,
    y.input.table, y.input.expansion⟩

def Claim (g : Graph) (s : Selection) (r : BoundRequest) (out : Outcome) : Prop :=
  ∃ y, readDeadline g s.model = some y ∧ y.bind g s = r ∧
    out.ordinary y.input.place = s.ordinary ∧ Checked y.input ∧ Verdict y.input out

theorem request_unique {g s r t a b} (h : Claim g s r a) (k : Claim g s t b) : r = t := by
  obtain ⟨x, rx, rfl, _⟩ := h
  obtain ⟨y, ry, rfl, _⟩ := k
  cases Option.some.inj (rx.symm.trans ry)
  rfl

/-- Even changing the supplied ordinary result cannot make opposite
judgments true of the same source and model. -/
theorem claim_exclusive {g} {s u : Selection} {r t history i far l} (same : s.model = u.model)
    (h : Claim g s r .holds) : ¬ Claim g u t (.refuted history i far l) := by
  obtain ⟨x, a, _, _, _, yes⟩ := h
  rintro ⟨y, b, _, _, _, bad⟩
  rw [← same] at b
  cases Option.some.inj (a.symm.trans b)
  exact exclusive yes bad

theorem request_exclusive {g g' s u r history i far l} (h : Claim g s r .holds) :
    ¬ Claim g' u r (.refuted history i far l) := by
  intro bad
  have same := (Exists.choose_spec h).2.1.trans (Exists.choose_spec bad).2.1.symm
  have graphs : g = g' := congrArg BoundRequest.graph same
  have choices : s = u := congrArg BoundRequest.selection same
  subst g'
  subst u
  exact claim_exclusive rfl h bad

end FairDeadlineStatementV11
