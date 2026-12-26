import FamilyBridge
import FamilyEval
import FamilyStatementV11
import V11Quote
import CanonicalQuote

/-!
# The bridge as one command

`family_read p "graph.json" "model" "T"` takes a graph, the name of a model and the name of the type that varies, and
nothing else. It declares, with `N` for the number of atoms of `T`:

- `p.graph`, the graph as it is in the file, and `p.program N`, `p.constraints N` and `p.start`, the index of `init`;
- `p.admitted`: under all free names, admission passes, with the plan that is written there;
- `p.reads`: at every size and under all free names, the reader gives `p.program N` with the states that `init` returns;
- `p.described`: the claim describes the source in the same way at every size;
- `p.varies`: the source gives `T` its atoms once, under free names;
- `p.today`: at the size of the source, today's reader `readC` gives `p.program` too, on the graph as it is;
- `p.claimed`: `FamilyClaim` for the source, if `p.program N` starts and is safe for all positive `N`.

So what is left to prove mentions neither the source nor names.

The program is found by running today's reader once, at a size that no other list in the source has, and by writing
`atoms N` for its list of atoms. A wrong guess fails in the kernel, which compares it to the reader with the names as
a variable.
-/

namespace F0.V11.Family
open Surface FamilyStatementV11 SourceStatementV11
open SourceDraft (Setting Scope)
open F0.Loading (Pending)

/-- What the reader makes of the graphs of a family, up to the run of `init`. -/
def ReadsAs (g : Graph) (m T : String) (P : Nat → Program) (K : Nat → List Constraint) (init : Nat) : Prop :=
  ∀ ls : List Ident, ls.isEmpty = false → fresh g T ls = true →
    ∀ vs, run (P ls.length).prog budget [] (.call init []) = .done vs false → vs.isEmpty = false →
      readC (withAtoms g m T ls) m = .ok ⟨{ P ls.length with starts := compact vs }, K ls.length⟩

/-- The source is described in the same way at every size. -/
def DescribedAs (g : Graph) (m T : String) (scope : Scope) (constraints : List Setting) (pending : List Pending)
    (coverage : F0.Canonical.Coverage) : Prop :=
  ∀ ls : List Ident, ls.isEmpty = false → fresh g T ls = true → describes (withAtoms g m T ls) m scope constraints coverage = true ∧
    pendingOf (withAtoms g m T ls) m = pending

/-- The source gives `T` its atoms exactly once, under names that are free. -/
def varies (g : Graph) (m T : String) : Bool :=
  match domains g m T with
  | [old] => !old.isEmpty && fresh g T old
  | _ => false

theorem fresh_names {g T} {ls : List Ident} (h : fresh g T ls = true) :
    distinct (ls.map (·.text)) = true ∧ ∀ x ∈ ls.map (·.text), builtinNames.contains x = false := by
  simp only [fresh, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (h.2 y hy).2

theorem describes_of {g m scope constraints coverage} (d : describes g m scope constraints coverage = true) :
    ∃ plan fs, Describes g m scope constraints (pendingOf g m) plan fs ∧ coverageOf plan = coverage := by
  unfold describes at d
  split at d
  · cases d
  rename_i plan fs p
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at d
  obtain ⟨⟨⟨om, ks⟩, cov⟩, all⟩ := d
  have open_ : pendingOf g m = plan.pending := by simp only [pendingOf, p]
  refine ⟨plan, fs, ⟨p, prepare_source p, om, open_, ks, ?_⟩, cov⟩
  rintro rfl
  obtain ⟨ex, pe⟩ : plan.view.metadata.excluded = [] ∧ plan.pending = [] := by
    rcases all with h | h
    · cases h
    · exact h
  exact ⟨by simp only [coverageOf, ex, pe, List.map_nil], open_.trans pe, plan_view p ex⟩

theorem count_names (ls : List Ident) : (ls.map Ident.text).length = ls.length := List.length_map _

/-- The program starts and is safe with `N` atoms. -/
def SafeAt (P : Nat → Program) (K : Nat → List Constraint) (init N : Nat) : Prop :=
  ∃ vs, run (P N).prog budget [] (.call init []) = .done vs false ∧ vs.isEmpty = false ∧
    Context.Safe ⟨{ P N with starts := compact vs }, K N⟩

theorem family_claim {g m T P K init scope ks pending coverage dl} (v : varies g m T = true)
    (reads : ReadsAs g m T P K init) (described : DescribedAs g m T scope ks pending coverage)
    (covers : ∀ N, (P N).scope = coverage) (deadlock : ∀ N, (P N).deadlock = dl)
    (safe : ∀ N, 0 < N → SafeAt P K init N) : FamilyClaim g m T scope ks pending dl where
  varies := by
    unfold varies at v
    split at v
    · rename_i old e
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at v
      exact ⟨old, e, v⟩
    · cases v
  every := by
    rintro N some ls rfl free
    obtain ⟨vs, start, nonempty, ok⟩ := safe _ some
    have names : ls.isEmpty = false := by cases ls with
      | nil => cases some
      | cons => rfl
    obtain ⟨d, rfl⟩ := described ls names free
    obtain ⟨plan, fs, d, covered⟩ := describes_of d
    refine ⟨plan, fs, d, _, ⟨reads ls names free vs start nonempty, ?_⟩, deadlock _, ok⟩
    exact (covers _).trans covered.symm

/-- A program with the states that it starts in. -/
abbrev startsWith (p : Program) (vs : List V) : Program := { p with starts := vs }

/-- At the size of the source this is about today's reader and the graph as it is. -/
theorem today_of {g m T P K init old vs} (v : varies g m T = true) (is : domains g m T = [old])
    (reads : ReadsAs g m T P K init)
    (start : run (P old.length).prog budget [] (.call init []) = .done vs false) (some : vs.isEmpty = false) :
    readC g m = .ok ⟨{ P old.length with starts := compact vs }, K old.length⟩ := by
  unfold varies at v
  rw [is] at v
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at v
  have r := reads old v.1 v.2 vs start some
  rwa [withAtoms_self is] at r

/-! ## The command -/

open Lean Meta Elab Command

def ofM {α} (what : String) : M α → MetaM α
  | .ok a => pure a
  | .error (.construct r s) => throwError "{what}: {r} at {s.lo}"
  | .error (.frame w) => throwError "{what}: {w}"
  | .error (.name x) => throwError "{what}: unknown name {x}"
  | .error .fuel => throwError "{what}: fuel"

private def ofLoad {α} (what : String) : Load α → MetaM α
  | .ok a => pure a
  | .gap g => ofM what (.error g)
  | .stop _ => throwError "{what}: the model does not start"

def ofOption {α} (what : String) : Option α → MetaM α
  | some a => pure a
  | none => throwError "{what}: none"

/-- What the reader makes of a graph, up to the run of `init`. -/
structure Parts where
  plan : Loading.Plan
  filters : List Filter
  all : List Item
  model : ModelItem
  env : Env
  rows : Defs
  defs : Defs
  program : Program
  init : Nat
  more : List Nat

/-- With `named`, that list stands for the declared invariants. -/
def partsOf (g : Graph) (m : String) (named : Option Surface.Expr := none) : MetaM Parts := do
  let (plan, filters) ← match prepare g m with
    | .ok r => pure r
    | .error e => throwError "admission: {e}"
  let (_, all) ← ofM "items" (ofRes (SourceSem.entryItems plan.view.graph))
  let items := all.filter (!isTest ·)
  let model ← ofM "model" (ofRes (SourceSem.selectModel m items))
  let es := match named with
    | some e => (entriesOf model).filter (fun | .set k _ _ => k.text != "invariants" | _ => true) ++ [.set ⟨"invariants", default⟩ e default]
    | none => entriesOf model
  let (_, env) ← ofLoad "environment" (environment items es)
  let rows ← ofM "constructors" (rows env)
  let defs ← ofM "constructors" (defsOf env)
  let (program, init, more) ← ofLoad "functions" <|
    front (link env) (fun d => (erase defs depth (.data d), holdsRange defs typeDepth [] (.data d)))
      plan (filters.map fun f => (f.kind, f.name)) es env defs
  pure { plan, filters, all, model, env, rows, defs, program, init, more }

/-- The longest list of atoms or constructors of the source. -/
def widest (g : Graph) : Nat := g.files.foldl (init := 0) fun n f => f.ast.items.foldl (init := n) fun n i =>
  match i with
  | .type t => match t.def_ with
    | .variant cs => max n cs.length
    | _ => n
  | .model x => x.entries.foldl (init := n) fun n e => match e with
    | .atoms _ xs _ => max n xs.length
    | _ => n
  | _ => n

/-- The list that the author calls inductive, if there is one. Admission leaves it out, so it is read before. -/
def inductiveOf (g : Graph) (m : String) : MetaM (Option Surface.Expr) := do
  let (_, _, _, es) ← match F0.V11.canonical g m with
    | .ok r => pure r
    | .error e => throwError e
  pure <| es.findSome? fun
    | .set k e _ => if k.text == "inductive" then some e else none
    | _ => none

/-- What the reader makes of the graph with some number of atoms that no list in the source has, and that number. -/
def markedParts (g : Graph) (m T : String) (named : Option Surface.Expr := none) : MetaM (Nat × Parts) := do
  let n := widest g + 1
  let names := (List.range (n * 64)).map (fun i => (⟨s!"atom{i}", default⟩ : Surface.Ident))
    |>.filter (fun x => !(taken g T).contains x.text) |>.take n
  pure (n, ← partsOf (withAtoms g m T names) m named)

/-- The value that `e` returns, by evaluation with the names of the atoms as a variable. -/
private def value (what : String) (e : Lean.Expr) : MetaM Lean.Expr := do
  let r ← head e
  match r.getAppFn.constName? with
  | some ``Except.ok | some ``Load.ok | some ``SourceSem.Res.ok => pure r.appArg!
  | _ => throwError "{what}: no value at every size"

/-- What is known about the names: there are some, and they differ. -/
private def factsOf (some_ free : Lean.Expr) : MetaM (List Fact) := do
  pure [← Fact.of some_, ← Fact.of (← mkAppM ``names_apart #[← mkAppM ``And.left #[← mkAppM ``fresh_names #[free]]])]

private def both (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let r ← head e
  unless r.isAppOfArity ``Prod.mk 4 do throwError "not a pair"
  pure (r.appFn!.appArg!, r.appArg!)

/-- `h : P`, for an equation `P` that the kernel must find true by evaluation. -/
def evaluated (p : Lean.Expr) : MetaM Lean.Expr := do
  let some (a, _, r) := p.eq? | throwError "not an equation"
  pure (mkApp2 (mkConst ``id [0]) p (mkApp2 (mkConst ``Eq.refl [← getLevel a]) a r))

/-- The theorem with these arguments. Each hypothesis that is not among them is left to the kernel. -/
private def fill (thm : Name) (known : List (Name × Lean.Expr)) : MetaM Lean.Expr := do
  let mut proof := mkConst thm
  let mut type := (← getConstInfo thm).type
  while type.isForall do
    let .forallE x t b _ := type | unreachable!
    let arg ← match known.lookup x with
      | some e => pure e
      | none => evaluated t
    proof := mkApp proof arg
    type := b.instantiate1 arg
  pure proof

def scopeOfList : List Setting → Lean.Expr
  | [] => mkConst ``Scope.Full
  | x :: xs => mkApp2 (mkConst ``Scope.Projected) (toExpr x) (toExpr xs)

def safeGoal (P K init : Lean.Expr) : MetaM Lean.Expr := withLocalDeclD `N (mkConst ``Nat) fun N => do
  let positive ← mkAppM ``LT.lt #[mkNatLit 0, N]
  mkForallFVars #[N] (← mkArrow positive (← mkAppM ``SafeAt #[P, K, init, N]))

def declare (name : Name) (type value : Lean.Expr) (thm : Bool) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if type.hasFVar || value.hasFVar || type.hasMVar || value.hasMVar then throwError "{name}: open term"
  -- So that an error of the kernel is an exception here.
  withOptions (Elab.async.set · false) do
    addDecl (if thm then .thmDecl { name, levelParams := [], type, value } else
      .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })

def graphAt (path : String) : MetaM Graph := do
  match Json.parse (← IO.FS.readFile path) >>= decodeGraph with
  | .ok g => pure g
  | .error e => throwError "{path}: {e}"

/-- See the head of this file. -/
elab "family_read " p:ident path:str model:str T:str : command => liftTermElabM do
  let (m, T) := (model.getString, T.getString)
  let g ← graphAt path.getString
  unless varies g m T do throwError "model {m} does not give {T} its atoms once"
  let ns := p.getId
  -- Today's reader, on the source and at a size that marks the atoms of `T`.
  let old ← partsOf g m
  let (n, new) ← markedParts g m T
  let d ← ofOption "type" (declAt old.env T)
  let row ← ofOption "type" (nth old.rows d)
  let ks ← ofOption "constraints" (attach new.filters new.more)
  let marker := toExpr (V.list ((List.range n).map fun i => .con i []))
  let nat := mkConst ``Nat
  let table := toExpr new.program.prog.defs
  let blankRow := toExpr ([] : List Ty)
  let sized (e : Lean.Expr) : MetaM Lean.Expr := withLocalDeclD `N nat fun N => do
    let domain := mkApp (mkConst ``V.list) (mkApp2 (mkConst ``atoms) (mkConst ``atomElems) N)
    let defs ← mkAppM ``setRow #[← mkAppM ``List.replicate #[N, blankRow], toExpr old.defs, mkRawNatLit d]
    mkLambdaFVars #[N] (e.replace fun x => if x == marker then some domain else if x == table then some defs else none)
  let graph := mkConst (ns ++ `graph)
  let program := mkConst (ns ++ `program)
  let constraints := mkConst (ns ++ `constraints)
  let start := mkConst (ns ++ `start)
  let listOf (t : Lean.Expr) := mkApp (mkConst ``List [0]) t
  declare (ns ++ `graph) (mkConst ``Graph) (toExpr g) false
  declare (ns ++ `program) (← mkArrow nat (mkConst ``Program)) (← sized (toExpr new.program)) false
  declare (ns ++ `constraints) (← mkArrow nat (listOf (mkConst ``Constraint))) (← sized (toExpr ks)) false
  declare (ns ++ `start) nat (mkRawNatLit new.init) false
  let (mE, tE) := (toExpr m, toExpr T)
  let yes := mkConst ``Bool.true
  -- The source gives the type its atoms once.
  let once ← mkEq (← mkAppM ``Family.varies #[graph, mE, tE]) yes
  declare (ns ++ `varies) once (← evaluated once) true
  -- The description of the source.
  let scope := scopeOfList (SourceDraft.omitted new.plan)
  let settings := toExpr (slots new.filters)
  let coverage := toExpr (coverageOf new.plan)
  let pending ← mkAppM ``pendingOf #[graph, mE]
  let described := mkAppN (mkConst ``DescribedAs) #[graph, mE, tE, scope, settings, pending, coverage]
  -- Admission, which may look at the names.
  let underNames (k : Lean.Expr → Lean.Expr → Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr :=
    withLocalDeclD `ls (listOf (mkConst ``Surface.Ident)) fun ls => do
      withLocalDeclD `some_ (← mkEq (← mkAppM ``List.isEmpty #[ls]) (mkConst ``Bool.false)) fun some_ => do
        withLocalDeclD `free (← mkEq (← mkAppM ``fresh #[graph, tE, ls]) yes) fun free => do
          mkLambdaFVars #[ls, some_, free] (← k ls some_ free)
  let proof ← underNames fun ls some_ free => do
    let (v, p) ← reduce (← factsOf some_ free) (← mkAppM ``prepare #[← mkAppM ``withAtoms #[graph, mE, tE, ls], mE])
    unless v.isAppOf ``Except.ok do throwError "admission: {v}"
    pure p
  declare (ns ++ `admitted) (← inferType proof) proof true
  let admitted (ls some_ free : Lean.Expr) : MetaM Fact := do
    let p := mkApp3 (mkConst (ns ++ `admitted)) ls some_ free
    Fact.of (← mkExpectedTypeHint p (← instantiateMVars (← inferType p)).headBeta)
  let proof ← underNames fun ls some_ free => do
    let g' ← mkAppM ``withAtoms #[graph, mE, tE, ls]
    let plan ← admitted ls some_ free
    let holds (e v : Lean.Expr) : MetaM Lean.Expr := do
      let (_, p) ← reduce [plan] e
      mkExpectedTypeHint p (← mkEq e v)
    mkAppM ``And.intro #[← holds (← mkAppM ``describes #[g', mE, scope, settings, coverage]) yes,
      ← holds (← mkAppM ``pendingOf #[g', mE]) pending]
  declare (ns ++ `described) described proof true
  -- The reader.
  let readsAs := mkAppN (mkConst ``ReadsAs) #[graph, mE, tE, program, constraints, start]
  let some target ← unfoldDefinition? readsAs | throwError "ReadsAs"
  let proof ← forallTelescope target.headBeta fun xs _ => do
    let #[ls, names_, free, vs, run_, some_] := xs | throwError "ReadsAs"
    let named ← mkAppM ``fresh_names #[free]
    let N ← mkAppM ``List.length #[ls]
    let g' ← mkAppM ``withAtoms #[graph, mE, tE, ls]
    let labels ← mkAppM ``List.map #[mkConst ``Surface.Ident.text, ls]
    let planned ← admitted ls names_ free
    let stages (admission : Lean.Expr) : MetaM (Array Lean.Expr) := do
      let (plan, fs) ← both (← value "admission" admission)
      let shown ← mkAppM ``Frontend.SafetyProjection.graph #[← mkAppM ``Loading.Plan.view #[plan]]
      let (x, all) ← both (← value "items" (← mkAppM ``SourceSem.entryItems #[shown]))
      let items ← withLocalDeclD `i (mkConst ``Item) fun i => do
        mkAppM ``List.filter #[← mkLambdaFVars #[i] (← mkAppM ``not #[← mkAppM ``isTest #[i]]), all]
      let model ← value "model" (← mkAppM ``SourceSem.selectModel #[mE, items])
      pure #[plan, fs, x, all, model, items, ← mkAppM ``entriesOf #[model]]
    let was ← stages (← mkAppM ``prepare #[graph, mE])
    let now ← stages planned.right
    let ds ← value "declarations" (← mkAppM ``declsOf #[was[5]!, was[6]!])
    let gs ← value "constants" (← mkAppM ``givens #[now[5]!, now[6]!])
    let names ← withLocalDeclD `g (mkConst ``Given) fun g => do
      mkAppM ``List.map #[← mkLambdaFVars #[g] (← mkAppM ``Given.name #[g]), gs]
    let bare ← value "names" (← mkAppM ``unreserved #[← mkAppM ``envOf #[now[5]!, gs, ds], names])
    let env ← value "constants" (← mkAppM ``constants #[← mkAppM ``List.length #[gs], bare, gs])
    let (P, K) := (mkApp program N, mkApp constraints N)
    let known : List (Name × Lean.Expr) := [(`g, g'), (`m, mE), (`plan, now[0]!), (`fs, now[1]!),
      (`x, now[2]!), (`all, now[3]!), (`model, now[4]!), (`ds, ds), (`gs, gs), (`bare, bare), (`env, env), (`planned, planned.proof),
      (`T, tE), (`d, mkRawNatLit d), (`ls, labels), (`N, N),
      (`R, toExpr old.rows), (`row, toExpr row), (`defs, toExpr old.defs), (`p, P), (`init, start), (`more, toExpr new.more), (`vs, vs),
      (`ks, K), (`distinct_, ← mkAppM ``And.left #[named]), (`free, ← mkAppM ``And.right #[named]),
      (`count, ← mkAppM ``count_names #[ls]), (`start, run_), (`some_, some_)]
    mkLambdaFVars xs (← fill ``read_atoms known)
  declare (ns ++ `reads) readsAs proof true
  -- Today's reader, at the size of the source.
  let [own] := domains g m T | throwError "atoms"
  let size := mkRawNatLit own.length
  let vs ← match run old.program.prog budget [] (.call old.init []) with
    | .done vs false => pure vs
    | _ => throwError "the model does not start"
  let (P, K) := (mkApp program size, mkApp constraints size)
  let begin_ ← mkAppM ``run #[← mkAppM ``Program.prog #[P], mkConst ``budget, toExpr ([] : List V),
    mkApp2 (mkConst ``Act.call) start (toExpr ([] : List Core))]
  let args : List (Name × Lean.Expr) := [(`g, graph), (`m, mE), (`T, tE), (`P, program), (`K, constraints), (`init, start),
    (`old, toExpr own), (`vs, toExpr vs), (`v, mkConst (ns ++ `varies)), (`reads, mkConst (ns ++ `reads)),
    (`start, ← evaluated (← mkEq begin_ (← mkAppM ``Run.done #[toExpr vs, mkConst ``Bool.false])))]
  let proof ← fill ``today_of args
  let read ← mkAppM ``readC #[graph, mE]
  let starts ← mkAppM ``compact #[toExpr vs]
  let base ← mkAppM ``startsWith #[P, starts]
  let context ← mkAppM ``Context.mk #[base, K]
  declare (ns ++ `today) (← mkEq read (← mkAppOptM ``Except.ok #[mkConst ``Refusal, none, context])) proof true
  -- What is left to prove.
  let steady (field : Name) (c : Lean.Expr) : MetaM Lean.Expr := withLocalDeclD `N nat fun N => do
    mkLambdaFVars #[N] (← evaluated (← mkEq (← mkAppM field #[mkApp program N]) c))
  let claimed ← withLocalDeclD `safe (← safeGoal program constraints start) fun h => do mkLambdaFVars #[h] (← fill ``family_claim [(`safe, h),
    (`g, graph), (`m, mE), (`T, tE), (`P, program), (`K, constraints), (`init, start),
    (`scope, scope), (`ks, settings), (`pending, pending), (`coverage, coverage), (`dl, toExpr new.program.deadlock),
    (`v, mkConst (ns ++ `varies)), (`reads, mkConst (ns ++ `reads)), (`described, mkConst (ns ++ `described)),
    (`covers, ← steady ``Program.scope coverage), (`deadlock, ← steady ``Program.deadlock (toExpr new.program.deadlock))])
  declare (ns ++ `claimed) (← inferType claimed) claimed true

end F0.V11.Family
