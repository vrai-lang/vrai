import FairDeadlineOrigin
import CanonicalQuote
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace FairDeadlineStatementV11.OriginControls
open Surface F0.V11

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- The parser's actual single-file graph. Edits below leave its successful
lowering metadata in place on purpose. That metadata cannot authorize an edit. -/
def file : Graph := inputGraph% "deadline.json"
def parent := "deadline_ok"
def child := "deadline_bad"
def span : Span := ⟨10, 90⟩
def ident (n : String) : Ident := ⟨n, span⟩
def path (ns : List String) : Path := ⟨ns.map ident, span⟩
def ty (n : String) : TypeExpr := .mk (.path (path [n]) []) span
def ref (ns : List String) : Expr := .mk (.path (path ns)) span
def method (n : String) := ref ["State", n]
def call (n : String) (es : List Expr) : Expr :=
  .mk (.call (ref [n]) (es.map fun e => .mk none e)) span
def box (e : Expr) : Expr := .mk (.block (.mk [] e span)) span
def seqOf (es : List Expr) : Expr := .mk (.seq es) span
def due (k : Nat) (e : Expr) : Expr := .mk (.within k (.mk [] e span)) span
def leads (a b : Expr) := call "leads_to" [a, b]
def start := method "start"
def finish := method "done"
def quick := method "quick"
def pair := leads start finish
def weak := call "weakly_fair" [method "direct"]
def setting (key : String) (e : Expr) := ModelEntry.set (ident key) e span

def edit (f : List Item → List Item) : Graph :=
  { file with files := file.files.map fun x => { x with ast := ⟨f x.ast.items⟩ } }

def change (m : String) (f : ModelItem → ModelItem) : Graph :=
  edit fun items => items.map fun
    | .model x => .model (if x.name.text == m then f x else x)
    | i => i

def add (m : String) (e : ModelEntry) :=
  change m fun x => { x with entries := x.entries ++ [e] }

def replaceSetting (key : String) (e : Expr) :=
  let update : ModelEntry → ModelEntry := fun
    | old@(.set name _ _) => if name.text == key then setting key e else old
    | old => old
  change parent fun x => { x with entries := x.entries.map update }

def inlineEntry (e : Expr) := replaceSetting "properties" (seqOf [e])

def methods (f : List FnItem → List FnItem) :=
  edit fun items => items.map fun
    | .impl i => .impl { i with items := f i.items }
    | i => i

def modifyFn (name : String) (f : FnItem → FnItem) :=
  methods fun fs => fs.map fun x => if x.name.text == name then f x else x

def named (e : Expr) := modifyFn "quick" fun f => { f with body := .mk [] e span }

def selection (m : String) : Selection := ⟨m, 10, 100, .holds⟩

def receipt (g : Graph) (s : Selection) : Option BoundRequest :=
  (readDeadline g s.model).map fun y => y.bind g s

def accepts (g : Graph) (m name : String) (k : Nat) (a b : String) : Bool :=
  match receipt g (selection m) with
  | none => false
  | some r =>
    decide (r.semantic.place = ⟨3, 0⟩) && r.semantic.name == name && r.semantic.k == k &&
    r.written.site.trigger.name == a && r.written.site.goal.name == b &&
    decide (r.semantic.written = [⟨2, 0⟩]) && r.semantic.instances.length == 1

/-- Check the original AST gate itself as well as the whole read. Later
type or admission failures must not be what makes a syntax control pass. -/
def refused (g : Graph) : Bool :=
  (Origin.written g parent).isNone && (readDeadline g parent).isNone

-- B3.1-5. Both models use the same writer, with different next and fairness.
theorem exported :
    accepts file parent "State::quick" 1 "start" "done" = true ∧
    accepts file child "State::quick" 1 "start" "done" = true := by decide +kernel

-- B3.2-3. Inline entry, zero changes, last u32 and first overflow.
theorem bounds :
    accepts (inlineEntry (due 0 pair)) parent "property 1" 0 "start" "done" = true ∧
    accepts (inlineEntry (due 4294967295 pair)) parent "property 1" 4294967295 "start" "done" = true ∧
    refused (inlineEntry (due 4294967296 pair)) = true := by decide +kernel

-- B3.2. Same named reference and site as the Rust same-IR lookalike.
def mimic := call "always" [.mk (.binary .implies start (due 1 (call "inevitably" [finish]))) span]

theorem handwritten :
    refused (named mimic) = true ∧ refused (inlineEntry mimic) = true := by decide +kernel

-- B3.2-3. No transparent blocks at any of the four boundaries.
theorem blocks :
    refused (inlineEntry (box quick)) = true ∧ refused (named (box (due 1 pair))) = true ∧
    refused (inlineEntry (due 1 (box pair))) = true ∧
    refused (inlineEntry (due 1 (leads (box start) finish))) = true := by decide +kernel

-- B3.2. No statements in either body, nested bound, or call for a reference.
def stmt := Stmt.require (.mk (.bool true) span) span

theorem spines :
    refused (modifyFn "quick" fun f => { f with body := .mk [stmt] (due 1 pair) span }) = true ∧
    refused (inlineEntry (.mk (.within 1 (.mk [stmt] pair span)) span)) = true ∧
    refused (named (due 1 (due 1 pair))) = true ∧ refused (named (due 1 (due 2 pair))) = true ∧
    refused (inlineEntry (.mk (.call quick []) span)) = true := by decide +kernel

-- B3.2. The alias target already exists and would be a valid deadline by itself.
def aliasEntry := methods fun fs => fs.flatMap fun f =>
  if f.name.text == "quick" then
    [{ f with name := ident "later" }, { f with body := .mk [] (method "later") span }]
  else [f]

theorem aliases :
    refused aliasEntry = true ∧
    refused (inlineEntry (due 1 (leads quick finish))) = true := by decide +kernel

-- B3.3. A still formula alone does not identify a Boolean declaration.
def badLeft (e : Expr) := refused (inlineEntry (due 1 (leads e finish)))
def truth : Expr := .mk (.bool true) span

theorem predicates :
    badLeft finish = true ∧ badLeft (.mk (.unary .not start) span) = true ∧
    badLeft (.mk (.binary .and start finish) span) = true ∧
    badLeft (.mk (.binary .or start finish) span) = true ∧
    badLeft (.mk (.binary .implies start finish) span) = true ∧
    badLeft (.mk (.closure [.mk (ident "v") (ty "State") span] truth) span) = true ∧
    badLeft (.mk (.lambda .fn [.mk (.mk (.path (path ["v"])) span) none span] none truth) span) = true :=
  by decide +kernel

-- B3.3. Only the unqualified operator with two positional arguments.
theorem arguments :
    refused (named (due 1 (.mk (.call (method "leads_to") [.mk none start, .mk none finish]) span))) = true ∧
    refused (named (due 1 (.mk (.call (ref ["leads_to"]) [.mk (some (ident "p")) start,
      .mk none finish]) span))) = true ∧
    refused (named (due 1 (call "leads_to" [start]))) = true := by decide +kernel

-- B3.2-3. Signature, resolution and uniqueness, including actions.
def duplicate (name : String) (kind : FnKind) :=
  methods fun fs => fs ++ fs.filterMap fun f =>
    if f.name.text == name then some { f with kind } else none

theorem shadowing :
    refused (duplicate "quick" .fn) = true ∧ refused (duplicate "start" .fn) = true ∧
    refused (duplicate "quick" .action) = true ∧ refused (duplicate "done" .action) = true ∧
    badLeft (method "missing") = true := by decide +kernel

def param (t : String) := Param.mk (ident "v") (ty t) span

theorem signatures :
    refused (modifyFn "quick" fun f => { f with selfParam := some ⟨.move, span⟩ }) = true ∧
    refused (modifyFn "quick" fun f => { f with params := [param "State"] }) = true ∧
    refused (modifyFn "quick" fun f => { f with ret := ty "Bool" }) = true ∧
    refused (modifyFn "start" fun f => { f with ret := ty "Int" }) = true ∧
    refused (modifyFn "start" fun f => { f with typeParams := [ident "T"] }) = true ∧
    refused (modifyFn "start" fun f => { f with params := [param "State"] }) = true := by decide +kernel

-- B3.3. Real typed state check after syntactic admission. Both bodies are well typed.
def explicitArg (t : String) := modifyFn "start" fun f =>
  { f with selfParam := none, params := [param t], body := .mk [] truth span }

theorem typed :
    accepts (explicitArg "State") parent "State::quick" 1 "start" "done" = true ∧
    (Origin.written (explicitArg "Int") parent).isSome = true ∧
    (readDeadline (explicitArg "Int") parent).isNone = true := by decide +kernel

-- B3.2-3. A free predicate and a free Temporal definition use simple paths.
def free (n ret : String) (ps : List Param) (e : Expr) : Item :=
  .fn { isSpec := false, kind := .fn, name := ident n, selfParam := none,
        params := ps, ret := ty ret, body := .mk [] e span, span := span }

def simple : Graph :=
  let g := inlineEntry (ref ["reply"])
  let p := free "ready" "Bool" [param "State"] truth
  let f := free "reply" "Temporal" [] (due 1 (leads (ref ["ready"]) finish))
  { g with files := g.files.map fun x => { x with ast := ⟨x.ast.items ++ [p, f]⟩ } }

theorem simple_paths : accepts simple parent "reply" 1 "ready" "done" = true := by decide +kernel

-- B3.1. Exact file identity, empty imports and same-file resolution.
def imported : Item :=
  .use ⟨⟨[], ident "other", span⟩, none, .glob, [], span⟩

theorem files :
    refused { file with files := file.files ++ file.files } = true ∧
    refused { file with entry := "other.spock" } = true ∧
    refused (edit (imported :: ·)) = true ∧
    badLeft (ref ["other", "State", "start"]) = true ∧
    refused (inlineEntry (ref ["other", "State", "quick"])) = true := by decide +kernel

-- B3.1. No other item kinds or trait/generic impl resolution.
theorem items :
    refused (edit (.type ⟨ident "Alias", [], .alias (ty "State"), span⟩ :: ·)) = true ∧
    refused (edit (.const ⟨ident "n", ty "Int", none, span⟩ :: ·)) = true ∧
    refused (edit (.trait ⟨.trait, ident "T", [], [], [], span⟩ :: ·)) = true ∧
    refused (edit fun xs => xs.map fun
      | .impl i => .impl { i with traitPath := some (path ["T"]) }
      | i => i) = true ∧
    refused (edit fun xs => xs.map fun
      | .impl i => .impl { i with typeParams := [ident "T"] }
      | i => i) = true := by decide +kernel

-- B3.1. Singleton sequence, complete lowering, unique settings and acyclic selection.
theorem selection_errors :
    refused (replaceSetting "properties" quick) = true ∧
    refused (replaceSetting "properties" (seqOf [quick, quick])) = true ∧
    refused (add parent (setting "properties" (seqOf [quick]))) = true ∧
    refused (change parent fun m => { m with base := some (ident child) }) = true ∧
    refused (edit fun xs => xs ++ xs.filter fun | .model _ => true | _ => false) = true ∧
    refused { file with lowered := [] } = true ∧
    refused { file with lowered := [(parent, some "failed")] } = true ∧
    refused { file with lowered := file.lowered ++ file.lowered } = true := by decide +kernel

-- B3.4-5. The edit must still read. Exhibit an unequal projection of the
-- exact receipt, including when the semantic request itself is unchanged.
def stale {α : Type} [DecidableEq α] (m : String) (g : Graph) (observe : BoundRequest → α) : Bool :=
  match receipt file (selection m), receipt g (selection m) with
  | some old, some fresh => decide (observe old ≠ observe fresh)
  | _, _ => false

def swapped := named (due 1 (leads finish start))
def overrideGraph := add child (setting "properties" (seqOf [quick]))

theorem reordered :
    accepts swapped parent "State::quick" 1 "done" "start" = true ∧
    stale parent swapped (fun r => (r.written.site.trigger, r.written.site.goal)) = true ∧
    stale parent swapped (fun r => (r.semantic.p, r.semantic.q)) = true ∧
    stale parent (named (due 2 pair)) (·.semantic.k) = true := by decide +kernel

theorem inherited :
    accepts overrideGraph child "State::quick" 1 "start" "done" = true ∧
    stale child overrideGraph (·.written.writer) = true ∧
    stale child overrideGraph (·.semantic) = false := by decide +kernel

-- Moving just the definition or using another declaration at the same
-- table index must invalidate the old source identity.
def moved (n : String) := modifyFn n fun f => { f with span := ⟨900, 999⟩ }

theorem locations :
    stale parent (moved "quick") (·.written.site.definition) = true ∧
    stale parent (moved "start") (·.written.site.trigger) = true ∧
    stale parent (moved "done") (·.written.site.goal) = true := by decide +kernel

-- B4. Exclude both kinds of filters and both kinds of view.
theorem reductions :
    refused (add parent (setting "constraints" (seqOf [start]))) = true ∧
    refused (add parent (setting "step_constraints" (seqOf []))) = true ∧
    refused (add parent (setting "symmetry" (seqOf []))) = true ∧
    refused (add parent (setting "view" start)) = true ∧
    refused (add parent (setting "changes_view" start)) = true := by decide +kernel

def withFair (es : List Expr) := replaceSetting "fairness" (seqOf es)
def viewed : Expr := .mk (.call (ref ["weakly_fair"])
  [.mk none (method "direct"), .mk (some (ident "changes")) start]) span

def family (n : Int) : Expr :=
  let domain := Expr.mk (.range (.mk (.int 0) span) (.mk (.int n) span) false) span
  let binder := Binder.mk (.mk (.path (path ["z"])) span) (.in_ domain) span
  .mk (.quant .all [binder] (.mk [] weak span)) span

/-- Observe the expansion before applying the non-vacancy guard. -/
def expansion (g : Graph) : Option Expansion :=
  match prepare g parent with
  | .ok (plan, []) =>
    match scene plan parent, leftOut plan "fairness" with
    | .ok (env, defs, owner), .ok (some f) => do
      let d ← declAt env owner
      (expansionOf env defs d (some f)).toOption
    | _, _ => none
  | _ => none

-- B4. A vacant second clause cannot pass on the strength of the first.
theorem vacant :
    ((expansion (withFair [weak, family 0])).map fun x =>
      (x.instances.length, x.vacant)) = some (1, [⟨2, 1⟩]) ∧
    (readDeadline (withFair [weak, family 0]) parent).isNone = true ∧
    (readDeadline (withFair []) parent).isNone = true ∧
    (expansion (withFair [viewed])).isNone = true ∧
    (readDeadline (withFair [viewed]) parent).isNone = true := by decide +kernel

-- B3.5. Bound values, strengths, action identities and order survive expansion.
def strong := call "strongly_fair" [method "detour"]

def clauseAction (r : BoundRequest) : Option Nat :=
  match r.expansion.table.acts[r.expansion.first - 1]? with
  | some (.call i _) => some i
  | _ => none

theorem duties :
    ((receipt (withFair [strong, family 2]) (selection parent)).map
      (·.semantic.instances)) = some
        [⟨⟨2, 0⟩, true, [], []⟩, ⟨⟨2, 1⟩, false, ["z"], [.int 0]⟩,
         ⟨⟨2, 1⟩, false, ["z"], [.int 1]⟩] ∧
    stale parent (withFair [strong]) (·.semantic.instances) = true ∧
    stale parent (withFair [call "weakly_fair" [method "detour"]]) clauseAction = true :=
  by decide +kernel

-- B.2.1. Changing only these settings keeps the semantic Request but
-- changes the effective diagnostic policy bound by the receipt.
theorem diagnostics :
    stale parent (add parent (setting "deadlock" (.mk (.bool false) span)))
      (·.refined.steps.context.base.deadlock) = true ∧
    stale parent (add parent (setting "terminal" finish))
      (·.refined.steps.context.base.terminal) = true := by decide +kernel

def relocated : Graph :=
  let entry := "elsewhere.spock"
  let files := file.files.map fun f => { f with path := entry }
  { file with entry := entry, files := files }

theorem source_identity :
    stale parent relocated (·.graph.entry) = true ∧
    (receipt file (selection child)).map (·.selection.model) = some child ∧
    (receipt file (selection parent)).map (·.selection.model) = some parent := by decide +kernel

-- B.2.2-3. Probe the actual gate independently of the constructor, so
-- malformed supplied contexts cannot pass a control by failing to parse.
def allowed (editContext : TemporalContext → TemporalContext) (editFair : Expansion → Expansion) : Bool :=
  match prepare file parent, readDeadline file parent with
  | .ok (plan, []), some y => Origin.supported plan (editContext y.input.older) (editFair y.input.expansion)
  | _, _ => false

theorem missing_written :
    allowed id id = true ∧ allowed id (fun x => { x with written := [] }) = false := by decide +kernel

def wrongScope (c : TemporalContext) : TemporalContext :=
  let s := c.refined.steps
  let ctx := { s.context with base := { s.context.base with scope := .full } }
  { c with refined := { c.refined with steps := { s with context := ctx } } }

def extraStanding (c : TemporalContext) : TemporalContext :=
  { c with refined := { c.refined with standings := [(⟨4, 0⟩, .unasked)] } }

theorem selection_scope :
    allowed wrongScope id = false ∧ allowed extraStanding id = false := by decide +kernel

/-- Alter just the step program, even though this model has no step
setting. The exact bound step table must distinguish this forged input. -/
def forgeTable (y : Reading) : Reading :=
  let c := y.input.older
  let s := c.refined.steps
  let steps := { s with table := { s.table with next := s.table.next + 1 } }
  let older := { c with refined := { c.refined with steps } }
  { y with input := { y.input with older } }

def tableDrift : Bool :=
  match readDeadline file parent with
  | none => false
  | some y =>
    let real := (y.bind file (selection parent)).refined.steps
    let fake := ((forgeTable y).bind file (selection parent)).refined.steps
    real.table.next == real.context.base.next && fake.table.next != real.table.next &&
      fake.context.base.next == real.context.base.next

theorem step_binding : tableDrift = true := by decide +kernel

-- B3.5. A receipt for different budgets cannot be reused.
theorem budgets :
    let s := selection parent
    (receipt file { s with cap := 9 }).map (·.selection) = some { s with cap := 9 } ∧
    (receipt file { s with work := 99 }).map (·.selection) = some { s with work := 99 } ∧
    s ≠ { s with cap := 9 } ∧ s ≠ { s with work := 99 } := by decide +kernel

-- B1. Repeats and both explicit indices are part of the ordinary binding.
theorem prefix_fields :
    let a : V := .con 0 [.int 0]
    let b : V := .con 0 [.int 1]
    let c : V := .con 0 [.int 2]
    let xs := [a, a, b, c]
    let got := (Outcome.refuted xs 0 3 ⟨[a, a, b], c, []⟩).ordinary ⟨3, 0⟩
    got = .refuted ⟨3, 0⟩ xs 0 3 ∧ got ≠ .refuted ⟨3, 0⟩ xs 1 2 ∧
    got ≠ .refuted ⟨3, 0⟩ [a, b, c] 0 2 ∧ got ≠ .refuted ⟨3, 1⟩ xs 0 3 := by decide +kernel

-- Exercise the broader scanner directly on action collisions and exhausted
-- operand depth, before whole-file ambiguity and bare-path checks intervene.
def localEnv : Env :=
  let fs := Origin.declarations (file.files.flatMap fun f => f.ast.items)
  { decls := [], aliases := [], funcs := fs.filter (·.item.kind == .fn),
    acts := fs.filter (·.item.kind == .action) }

def collide (n : String) : Env :=
  { localEnv with acts := localEnv.acts ++ localEnv.funcs.filterMap fun c =>
      if c.item.name.text == n then some { c with item := { c.item with kind := .action } } else none }

def boxes : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e => box (boxes n e)

theorem scanner :
    let q : Query := ⟨⟨3, 0⟩, quick⟩
    (DueOrigin.origin localEnv q).isSome = true ∧
    (DueOrigin.origin (collide "quick") q).isNone = true ∧
    (DueOrigin.origin (collide "start") q).isNone = true ∧
    DueOrigin.operand localEnv namedDepth (boxes 31 start) = true ∧
    DueOrigin.operand localEnv namedDepth (boxes 32 start) = false := by decide +kernel

open Lean in
run_cmd do
  for root in [``source, ``source_programs, ``request_unique, ``claim_exclusive, ``request_exclusive,
      ``exported, ``bounds, ``handwritten, ``blocks, ``spines, ``aliases, ``predicates,
      ``arguments, ``shadowing, ``signatures, ``typed, ``simple_paths, ``files, ``items, ``selection_errors,
      ``reordered, ``inherited, ``locations, ``reductions, ``vacant, ``duties, ``budgets,
      ``diagnostics, ``source_identity, ``missing_written, ``selection_scope, ``step_binding,
      ``prefix_fields, ``scanner] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end FairDeadlineStatementV11.OriginControls
