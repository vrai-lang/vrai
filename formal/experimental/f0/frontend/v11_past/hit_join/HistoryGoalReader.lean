import HitSelection
import HitLayout
import HitBinding
import HitRead
import HitChain
import V11HandleRead

/-!
# Reading history goals from one entry file (F0027)

The input is the parser graph. There is no independent file identifier in a
span. Keep that graph, the selected original model, and the checked normal
form together. No theorem here checks bytes or individual identifier spans.
-/

namespace F0.V11.HistoryGoalReader
open Surface

abbrev R := Except Refusal

-- Keep successful equations with the data they justify. In particular,
-- normalization errors and loader stops survive the join unchanged.
private def single {α : Type} (why : String) :
    (xs : List α) → R {x // xs = [x]}
  | [x] => .ok ⟨x, rfl⟩
  | _ => .error (.admission why)

private def present {α : Type} (why : String) :
    (o : Option α) → R {x // o = some x}
  | some x => .ok ⟨x, rfl⟩
  | none => .error (.admission why)

private def requireThat (why : String) :
    (b : Bool) → R {_u : Unit // b = true}
  | true => .ok ⟨(), rfl⟩
  | false => .error (.admission why)

private def checked {α : Type} :
    (c : Handle.Check α) → R {x // c = .ok x}
  | .ok x => .ok ⟨x, rfl⟩
  | .error e => .error (.admission e)

private def loaded {α : Type} :
    (c : Load α) → R {x // c = .ok x}
  | .ok x => .ok ⟨x, rfl⟩
  | .gap g => .error (.gap g)
  | .stop s => .error (.stop s)

private def elaborated {α : Type} :
    (c : M α) → R {x // c = .ok x}
  | .ok x => .ok ⟨x, rfl⟩
  | .error g => .error (.gap g)

def localFile (f : SourceFile) : Bool :=
  f.ast.items.all fun | .use _ => false | _ => true

structure Source (g : Graph) (name : String) where
  file : SourceFile
  model : ModelItem
  world : Handle.World
  normal : Handle.Normal
  image : SourceFile
  givens : List F0.V11.Given
  env : Env
  sole : g.files = [file]
  entry : file.path = g.entry
  localOnly : localFile file = true
  selected : Handle.modelsOf name file.ast.items = [model]
  noBase : model.base = none
  original : Handle.worldOf file.ast.items model = .ok world
  normalized : Handle.normalize g name = .ok normal
  oneImage : normal.graph.files = [image]
  validated : environment image.ast.items normal.entries = .ok (givens, env)

def prepare (g : Graph) (name : String) : R (Source g name) := do
  let n ← checked (Handle.normalize g name)
  let f ← single "entry file" g.files
  let path ← requireThat "entry path" (f.val.path == g.entry)
  let imports ← requireThat "imports" (localFile f.val)
  let m ← single "model" (Handle.modelsOf name f.val.ast.items)
  let base ← requireThat "inherited model" m.val.base.isNone
  let w ← checked (Handle.worldOf f.val.ast.items m.val)
  let image ← single "normalized file" n.val.graph.files
  let e ← loaded (environment image.val.ast.items n.val.entries)
  return ⟨f.val, m.val, w.val, n.val, image.val, e.val.1, e.val.2, f.property,
    eq_of_beq path.property, imports.property, m.property, Option.isNone_iff_eq_none.mp base.property,
    w.property, n.property, image.property, e.property⟩

def structs (items : List Item) (owner : String) : List StructItem :=
  items.filterMap fun
    | .struct s => if s.name.text == owner then some s else none
    | _ => none

def concrete (items : List Item) (owner : String) : Bool :=
  items.all fun
    | .type t => t.name.text != owner
    | .impl i => i.ty.text != owner ||
        (i.typeParams.isEmpty && i.tyArgs.isEmpty && i.traitArgs.isEmpty)
    | _ => true

def uniqueStruct (env : Env) (owner : String) : Bool :=
  match env.decls.filter (·.1 == owner) with
  | [(_, .struct _)] =>
    !env.aliases.any (·.1 == owner) && !env.genericAliases.any (·.1 == owner)
  | _ => false

def bindingAt (es : List ModelEntry) (b : Handle.Binding) : Bool :=
  match es[b.position]?.bind ModelEntry.handler? with
  | some (i, h) => i.text == b.effect && h.text == b.handler
  | none => false

def carriers (s : StructItem) (effect : String) : List (FieldDecl × Nat) :=
  s.fields.zipIdx.filter fun row => (Handle.slotOf row.1).any (·.effect == effect)

def keyOf (env : Env) : Option TypeExpr → M (Option Ty)
  | none => .ok none
  | some t => some <$> typeOf env.declared depth t

variable {g : Graph} {name : String}

/-- The index counts *all* fields. Count matching slots before asking
whether the sole match is ghost. Likewise count all declarations before
checking their kind or type parameters. -/
structure Slot (s : Source g name) (effect : String) where
  effectDecl : TraitItem
  binding : Handle.Binding
  state : StructItem
  handler : StructItem
  field : FieldDecl
  index : Nat
  slot : Handle.Slot
  receiver : Nat
  key : Option Ty
  layout : HitLayout.Layout
  oneEffect : (Handle.traitsOf s.file.ast.items).filter (·.name.text == effect) = [effectDecl]
  isEffect : (effectDecl.keyword == .effect) = true
  oneBinding : s.world.bindings.filter (·.effect == effect) = [binding]
  boundName : binding.effect = effect
  atEntry : bindingAt s.model.entries binding = true
  oneState : structs s.file.ast.items s.world.owner = [state]
  oneHandler : structs s.file.ast.items binding.handler = [handler]
  mono : handler.typeParams = []
  plain : concrete s.file.ast.items binding.handler = true
  declared : uniqueStruct s.env binding.handler = true
  oneField : carriers state effect = [(field, index)]
  ghost : field.name.text.startsWith "#" = true
  parsed : Handle.slotOf field = some slot
  receiverAt : declAt s.env binding.handler = some receiver
  keyType : keyOf s.env slot.key = .ok key
  checkedLayout : HitLayout.check s.env s.world.owner index field.name.text receiver key = some layout

def resolve (s : Source g name) (effect : String) : R (Slot s effect) := do
  let items := s.file.ast.items
  let t ← single "effect" ((Handle.traitsOf items).filter (·.name.text == effect))
  let kind ← requireThat "expected effect" (t.val.keyword == .effect)
  let b ← single "binding" (s.world.bindings.filter (·.effect == effect))
  let same ← requireThat "binding name" (b.val.effect == effect)
  let pos ← requireThat "binding position" (bindingAt s.model.entries b.val)
  let st ← single "state" (structs items s.world.owner)
  let h ← single "handler" (structs items b.val.handler)
  let mono ← requireThat "generic handler" h.val.typeParams.isEmpty
  let plain ← requireThat "handler alias or specialization" (concrete items b.val.handler)
  let owner ← requireThat "handler declaration" (uniqueStruct s.env b.val.handler)
  let row ← single "effect field" (carriers st.val effect)
  let ghost ← requireThat "non-ghost carrier" (row.val.1.name.text.startsWith "#")
  let slot ← present "carrier type" (Handle.slotOf row.val.1)
  let d ← present "handler index" (declAt s.env b.val.handler)
  let k ← elaborated (keyOf s.env slot.val.key)
  let l ← present "carrier layout"
    (HitLayout.check s.env s.world.owner row.val.2 row.val.1.name.text d.val k.val)
  return ⟨t.val, b.val, st.val, h.val, row.val.1, row.val.2, slot.val, d.val, k.val, l.val,
    t.property, kind.property, b.property, eq_of_beq same.property, pos.property,
    st.property, h.property, List.isEmpty_iff.mp mono.property, plain.property, owner.property,
    row.property, ghost.property, slot.property, d.property, k.property, l.property⟩

theorem slot_sound {s : Source g name} {effect : String} (r : Slot s effect) :
    r.state.fields[r.index]? = some r.field ∧ r.slot.effect = effect ∧
    r.layout.types[r.index]? = some (HitLayout.expected r.receiver r.key) ∧
    defsOf s.env = .ok (HitLayout.project r.layout.raw) := by
  have member : (r.field, r.index) ∈ carriers r.state effect := by
    rw [r.oneField]
    exact List.mem_singleton_self _
  unfold carriers at member
  obtain ⟨pos, same⟩ := List.mem_filter.mp member
  change (Handle.slotOf r.field).any (·.effect == effect) = true at same
  rw [r.parsed] at same
  change (r.slot.effect == effect) = true at same
  have layout := HitLayout.check_sound r.checkedLayout
  exact ⟨List.mk_mem_zipIdx_iff_getElem?.mp pos, eq_of_beq same, layout.2.2.2.1,
    (HitLayout.projection layout.1).2.1⟩

/-! ## One row per occurrence, including repetitions -/

structure Row (s : Source g name) where
  stage : HitSelection.Stage
  carrier : Slot s stage.owner
  predicate : Nat
  noAction : (s.env.acts.zipIdx.filter
    (HitBinding.hasName carrier.binding.handler stage.method)).isEmpty = true
  bound : HitBinding.check s.env carrier.binding.handler carrier.receiver stage.method predicate = true

def bindStage (s : Source g name) (stage : HitSelection.Stage) : R (Row s) := do
  let c ← resolve s stage.owner
  let owner := c.binding.handler
  let a ← requireThat "action collision"
    (s.env.acts.zipIdx.filter (HitBinding.hasName owner stage.method)).isEmpty
  let i ← elaborated (functionNamed s.env owner stage.method)
  let b ← requireThat "history predicate" (HitBinding.check s.env owner c.receiver stage.method i.val)
  return ⟨stage, c, i.val, a.property, b.property⟩

def rowOf (s : Source g name) : Expr → R (Row s)
  | .mk (.path ⟨[a, b], p⟩) sp => bindStage s ⟨a.text, b.text, p, sp⟩
  | _ => .error (.admission "history path")

structure Ladder (s : Source g name) where
  position : Nat
  entrySpan : Span
  listSpan : Span
  rows : List (Row s)
  aligned : HitSelection.check s.file.ast name
    ⟨position, entrySpan, listSpan, rows.map (·.stage)⟩ = .ok ()

private def selected :
    (r : SourceSem.Res Unit) → R {_u : Unit // r = .ok ()}
  | .ok () => .ok ⟨(), rfl⟩
  | .gap why => .error (.gap why)
  | .fault => .error (.admission "history selection")

def ladder (s : Source g name) : R (Ladder s) := do
  let entry ← single "covers assignment" (s.model.entries.zipIdx.filter HitSelection.isCover)
  let (.set _ (.mk (.seq xs) ls) es, i) := entry.val | throw (.admission "history list")
  let rows ← xs.mapM (rowOf s)
  let h ← selected (HitSelection.check s.file.ast name ⟨i, es, ls, rows.map (·.stage)⟩)
  return ⟨i, es, ls, rows, h.property⟩

/-! ## Link the history roots alongside the ordinary obligations

This local fragment reads every setting. Only the two extra settings
handled here (terminal and covers) are outside SourceSem.entriesRead.
In particular a constraint, refinement or spec cannot silently disappear.
-/

structure Inputs where
  state : Nat
  init : Nat
  next : Nat
  asms : List Nat
  invs : List Nat
  deadlock : Bool
  terminal : Option Nat

def inputs (s : Source g name) : Load Inputs := do
  let es := s.normal.entries
  let env := s.env
  Load.of (readableItems s.normal.graph s.image.ast.items)
  let keys := es.filterMap fun | .set k _ _ => some k.text | _ => none
  if !distinct keys then .gap (.frame "repeated key") else
  Load.of (ofRes (SourceSem.entriesRead (es.filter fun
    | .set k _ _ => k.text != "covers" && k.text != "terminal"
    | _ => true)))
  let (owner, init, false) ← stateAction env es "init" | .gap (.frame "init signature")
  let (other, next, true) ← stateAction env es "next" | .gap (.frame "next signature")
  if owner != s.world.owner || other != owner then .gap (.frame "state owner") else
  let some d := declAt env owner | .gap (.name owner)
  let .struct _ ← Load.of (decl env d) | .gap (.frame "state type")
  for i in [init, next] do
    let some c := nth env.acts i | .gap (.frame "state action")
    let t ← Load.of (result env owner c.item)
    if !sameTy depth t (.data d) then .gap (.frame "state type")
  let asms ← Load.of <| do
    (← listAt es "assumptions").mapM fun e => match SourceSem.bare e with
      | some f => functionNamed env "" f.text
      | none => throw (.frame "assumption name")
  let invs ← Load.of <| do
    (← listAt es "invariants").mapM fun e => match SourceSem.pair e with
      | some (o, f) => if o.text == owner then functionNamed env owner f.text
        else throw (.frame "invariant owner")
      | none => throw (.frame "invariant path")
  let deadlock ← Load.of <| match SourceSem.settingAt es "deadlock" with
    | none => pure Scope.DeadlockPolicy.absent
    | some (j, .mk (.bool b) sp, _) => pure (.explicit j b sp)
    | some (_, .mk _ sp, _) => no "deadlock" sp
  let terminal ← Load.of <| match SourceSem.settingAt es "terminal" with
    | none => pure none
    | some (_, e, sp) => do
      unless deadlock.enabled do no "terminal without deadlock" sp
      let some (o, f) := SourceSem.pair e | no "terminal path" sp
      unless o.text == owner do no "terminal owner" sp
      some <$> functionNamed env owner f.text
  return ⟨d, init, next, asms, invs, deadlock.enabled, terminal⟩

variable {s : Source g name}

def roots (i : Inputs) (a : Ladder s) : List Entry :=
  ([(true, i.init), (true, i.next)] ++
    (i.asms ++ i.invs ++ i.terminal.toList).map (false, ·)) ++
    a.rows.map (fun r => (false, r.predicate))

def start (i : Inputs) (p : Prog) : Load (List V) := do
  assumptions p 0 i.asms
  match run p budget [] (.call i.init []) with
  | .gap why => .gap why
  | .done _ true => .stop .initFault
  | .done [] false => .stop .emptyStart
  | .done vs false => pure (compact vs)

def operations (s : Source g name) : List Nat :=
  (s.env.acts.zipIdx.filter (fun row => s.normal.operation row.1)).map (·.2)

/-- The only inputs to the reader are the parser graph and the model name.
Every successful value carries the equations for that very pair. -/
structure Reader (g : Graph) (name : String) where
  source : Source g name
  stages : Ladder source
  args : Inputs
  defs : Defs
  linked : Prog
  starts : List V
  obligations : inputs source = .ok args
  projection : defsOf source.env = .ok defs
  constantsOk : constBounds defs source.givens source.env.consts = .ok ()
  linkage : linkModel source.env (roots args stages) = .ok linked
  commitOk : Handle.committed linked (operations source) = true
  initial : start args { linked with defs := defs } = .ok starts

def read (g : Graph) (name : String) : R (Reader g name) := do
  let source ← prepare g name
  let a ← ladder source
  let i ← loaded (inputs source)
  let ds ← elaborated (defsOf source.env)
  let bounds ← loaded (constBounds ds.val source.givens source.env.consts)
  let p ← elaborated (linkModel source.env (roots i.val a))
  let safe ← requireThat "handler commit" (Handle.committed p.val (operations source))
  let vs ← loaded (start i.val { p.val with defs := ds.val })
  return ⟨source, a, i.val, ds.val, p.val, vs.val, i.property, ds.property, bounds.property,
    p.property, safe.property, vs.property⟩

def Reader.program (r : Reader g name) : Program :=
  { scope := .full, prog := { r.linked with defs := r.defs }, next := r.args.next
    invariants := r.args.invs, state := erase r.defs depth (.data r.args.state)
    bounded := holdsRange r.defs typeDepth [] (.data r.args.state)
    deadlock := r.args.deadlock, terminal := r.args.terminal, starts := r.starts }

def Row.path (row : Row s) : HitRead.Carrier :=
  match row.carrier.key with
  | some _ => .keyed row.carrier.index
  | none => .field row.carrier.index

def Row.goal (row : Row s) (p : Prog) : HitRead.Goal :=
  ⟨p, row.carrier.layout.types, row.path, row.predicate⟩

def Reader.goals (r : Reader g name) : List HitRead.Goal :=
  r.stages.rows.map fun row => row.goal r.program.prog

/-- One import-free entry file witnesses the entire list. Only the path,
expression, list and assignment spans are checked, not identifier spans. -/
theorem goals_sound (r : Reader g name) :
    g.files = [r.source.file] ∧ r.source.file.path = g.entry ∧ localFile r.source.file = true ∧
    ∃ (k : Ident) (xs : List Expr), k.text = "covers" ∧
      r.source.model.entries[r.stages.position]? =
        some (.set k (.mk (.seq xs) r.stages.listSpan) r.stages.entrySpan) ∧
      0 < xs.length ∧ xs.length = r.goals.length ∧
      ∀ (j : Nat) (goal : HitRead.Goal), r.goals[j]? = some goal →
        ∃ (row : Row r.source) (a b : Ident),
          r.stages.rows[j]? = some row ∧
          xs[j]? = some (.mk (.path ⟨[a, b], row.stage.pathSpan⟩) row.stage.span) ∧
          a.text = row.stage.owner ∧ b.text = row.stage.method ∧
          goal = row.goal r.program.prog := by
  obtain ⟨m, k, xs, sel, _, key, entry, _, nonempty, len, each⟩ :=
    HitSelection.check_sound r.stages.aligned
  have same : m = r.source.model := (List.cons.inj (sel.symm.trans r.source.selected)).1
  subst m
  refine ⟨r.source.sole, r.source.entry, r.source.localOnly, k, xs, key, entry, nonempty, ?_, ?_⟩
  · change xs.length = (r.stages.rows.map (·.stage)).length at len
    simpa only [Reader.goals, List.length_map] using len
  · intro j goal atGoal
    rw [Reader.goals, List.getElem?_map, Option.map_eq_some_iff] at atGoal
    obtain ⟨row, pos, eq⟩ := atGoal
    have stage : (r.stages.rows.map (·.stage))[j]? = some row.stage := by
      simp only [List.getElem?_map, pos, Option.map_some]
    obtain ⟨a, b, path, _, _, left, right⟩ := each j row.stage stage
    exact ⟨row, a, b, pos, path, left, right, eq.symm⟩

/-- The actual function table contains the compiled body of that spec
method. A different function with an identical signature is insufficient. -/
theorem linked_sound (r : Reader g name) (row : Row r.source) (member : row ∈ r.stages.rows) :
    r.program.prog.defs = HitLayout.project row.carrier.layout.raw ∧
    functionNamed r.source.env row.carrier.binding.handler row.stage.method = .ok row.predicate ∧
    ∃ f body, r.source.env.funcs[row.predicate]? = some f ∧
      f.owner = row.carrier.binding.handler ∧ f.item.name.text = row.stage.method ∧
      f.item.isSpec = true ∧ compileFn r.source.env f = .ok body ∧
      r.program.prog.funcs[row.predicate]? = some body := by
  have root : (false, row.predicate) ∈ roots r.args r.stages := by
    unfold roots
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨row, member, rfl⟩
  obtain ⟨f, body, atFn, compiled, code⟩ := link_body (linkModel_link r.linkage) root
  rw [nth_eq] at atFn code
  obtain ⟨_, _, ⟨c, atC, own, method, _, _, _, spec, _⟩, named⟩ := HitBinding.check_sound row.bound
  have same := Option.some.inj (atFn.symm.trans atC)
  subst c
  exact ⟨Except.ok.inj (r.projection.symm.trans (slot_sound row.carrier).2.2.2),
    named, f, body, atFn, own, method, spec, compiled, code⟩

def Reader.readers (r : Reader g name) : List HitChain.GoalReader :=
  r.goals.map HitRead.read

def Reader.check (r : Reader g name) (xs : List V) (hits : List HitChain.Hit) : SourceSem.Res Bool :=
  HitChain.check r.program r.readers xs hits

theorem history_sound (r : Reader g name) {xs hits} (h : r.check xs hits = .ok true) :
    hits ≠ [] ∧ r.program.path xs.reverse ∧
    (∃ v vs, xs = v :: vs ∧ v ∈ r.program.starts ∧ HitChain.Edges r.program v vs) ∧
    (∀ w ∈ xs, r.program.diagnostic w = .ok none) ∧ HitChain.Ordered xs 0 r.readers hits :=
  HitChain.check_sound h

/-- Explain a failed witness separately from a predicate evaluated to
false. No miss establishes unreachability. Only check can produce a hit. -/
inductive Outcome where
  | hit
  | miss
  | predicateFalse (stage : Nat)
  | fault
  | unsupported (why : SourceSem.Gap)

private def explain (xs : List V) (i j : Nat) :
    List HitChain.GoalReader → List HitChain.Hit → Outcome
  | goal :: gs, h :: hs =>
    if h.offset = i + h.depth then
      match xs[h.offset]? with
      | some v => match goal v h.key with
        | .ok false => .predicateFalse j
        | .ok true => explain xs h.offset (j + 1) gs hs
        | .gap why => .unsupported why
        | .fault => .fault
      | none => .miss
    else .miss
  | _, _ => .miss

def Reader.outcome (r : Reader g name) (xs : List V) (hits : List HitChain.Hit) : Outcome :=
  match r.check xs hits with
  | .ok true => .hit
  | .fault => .fault
  | .gap why => .unsupported why
  | .ok false => match xs with
    | [] => .miss
    | v :: vs => if mem v r.program.starts then
        match HitChain.walk r.program v vs with
        | .ok true => explain xs 0 0 r.readers hits
        | _ => .miss
      else .miss

end F0.V11.HistoryGoalReader
