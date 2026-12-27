import Lean.Meta.Tactic.Rewrite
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

abstract_constant F0.V11.ctorNamed in F0.V11.readC as F0.V11.ByList
abstract_constant F0.V11.ctorNamed in F0.V11.Wide.linkModel as F0.V11.ListLink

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

/-- Specialize admission at the original names so checking the pending
obligations does not have to run the linker again on the source. -/
private theorem pending_original {g m T old plan fs} (is : domains g m T = [old])
    (planned : prepare (withAtoms g m T old) m = .ok (plan, fs)) :
    pendingOf g m = plan.pending := by
  rw [withAtoms_self is] at planned
  simp only [pendingOf, planned]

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
  | .stop (.assumptionFalse i) => throwError "{what}: assumption {i} is false"
  | .stop (.assumptionFault i) => throwError "{what}: assumption {i} faults"
  | .stop _ => throwError "{what}: the model does not start"

def ofOption {α} (what : String) : Option α → MetaM α
  | some a => pure a
  | none => throwError "{what}: none"

private def unresolved := "modules: unresolved name "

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
  asms : List Nat

/-- With `named`, that list stands for the declared invariants. -/
def partsOf (g : Graph) (m : String) (named : Option Surface.Expr := none)
    (onMissing : Refusal → MetaM Unit := fun _ => pure ()) : MetaM Parts := do
  let (plan, filters) ← match prepare g m with
    | .ok r => pure r
    | .error e =>
      onMissing (.admission e)
      throwError "admission: {e}"
  let (_, all) ← ofM "items" (ofRes (SourceSem.entryItems plan.view.graph))
  let items := all.filter (!isTest ·)
  let model ← ofM "model" (ofRes (SourceSem.selectModel m items))
  let es := match named with
    | some e => (entriesOf model).filter (fun | .set k _ _ => k.text != "invariants" | _ => true) ++ [.set ⟨"invariants", default⟩ e default]
    | none => entriesOf model
  let loaded := environment items es
  if let .gap (.name x) := loaded then onMissing (.gap (.name x))
  let (_, env) ← ofLoad "environment" loaded
  let rows ← ofM "constructors" (rows env)
  let defs ← ofM "constructors" (defsOf env)
  let (program, init, more, asms) ← ofLoad "functions" <|
    assemble (linkModel env) (fun d => (erase defs depth (.data d), holdsRange defs typeDepth [] (.data d)))
      plan (filters.map fun f => (f.kind, f.name)) es env defs
  let () ← ofLoad "functions" (assumptions program.prog 0 asms)
  pure { plan, filters, all, model, env, rows, defs, program, init, more, asms }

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

/-- The kernel cannot reduce the string search in constructor lookup.
Rewrite just that search to list membership and retain the proof that
the lookup is unchanged for every environment, hint and name. -/
noncomputable def listCtor : {f // ctorNamed = f} := by
  refine ⟨?lookup, ?same⟩
  case same =>
    conv =>
      lhs
      unfold ctorNamed
      simp only [String.contains_char_eq]

theorem readC_by_list : readC = ByList.readC listCtor.val :=
  ByList.readC.same.trans (congrArg ByList.readC listCtor.property)

private theorem constants_by_list (n : Nat) (env : Env) (gs : List Given) :
    constants n env gs = ByList.constants listCtor.val n env gs :=
  congrArg (fun f => f n env gs)
    (ByList.constants.same.trans (congrArg ByList.constants listCtor.property))

private def constantFact (env gs : Lean.Expr) : MetaM Fact := do
  Fact.of (← mkAppM ``constants_by_list #[← mkAppM ``List.length #[gs], env, gs])

/-- Check a single renaming at the original size with the reader in the claim.
The larger list used to find the program is not evidence of a name dependency. -/
private noncomputable def losesName (g : Graph) (m T x y : String) (atLink : Bool) : Bool :=
  match domains g m T with
  | [old] =>
    let ls := old.map fun a => if a.text == x then { a with text := y } else a
    old.any (·.text == x) && x != y && fresh g T ls &&
      match ByList.readC listCtor.val (withAtoms g m T ls) m with
      | .error (.admission e) => atLink && e == unresolved ++ x
      | .error (.gap (.name z)) => !atLink && z == x
      | _ => false
  | _ => false

/-- Pick fresh names without retaining an atom used in a fixed binding. -/
def freshNames (g : Graph) (T : String) (old : List Surface.Ident) (n : Nat) : List Surface.Ident :=
  let excluded := taken g T ++ builtinNames ++ old.map (·.text)
  (List.range (n + excluded.length)).map (fun i => (⟨s!"atom{i}", default⟩ : Surface.Ident))
    |>.filter (fun x => !excluded.contains x.text) |>.take n

/-- What the reader makes of the graph with some number of atoms that no list in the source has, and that number. -/
def markedParts (g : Graph) (m T : String) (named : Option Surface.Expr := none) : MetaM (Nat × Parts) := do
  let n := widest g + 1
  let old := (domains g m T).flatten
  let names := freshNames g T old n
  let explain (failure : Refusal) : MetaM Unit := do
    -- The marker error only proposes a name. Check the exact failure again
    -- after changing that one atom at the original size.
    let candidate := match failure with
      | .admission e => if e.startsWith unresolved then some ((e.drop unresolved.length).toString, true) else none
      | .gap (.name x) => some (x, false)
      | _ => none
    let some (x, atLink) := candidate | return
    let some y := names.head? | return
    let test ← mkAppM ``losesName #[toExpr g, toExpr m, toExpr T, toExpr x, toExpr y.text, toExpr atLink]
    if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) test (mkConst ``Bool.true) then
      let change := s!"renaming {T} atom {x} to {y.text} at size {old.length}"
      if atLink then throwError "admission: {change} fails with {unresolved}{x}"
      throwError "environment: {change} leaves a fixed binding with unknown name {x}"
  try
    pure (n, ← partsOf (withAtoms g m T names) m named explain)
  catch e =>
    throwError "resizing {T} to {names.length} atoms: {e.toMessageData}"

/-- The value that `e` returns, by evaluation with the names of the atoms as a variable. -/
private def value (what : String) (e : Lean.Expr) : MetaM Lean.Expr := do
  let r ← head e
  match r.getAppFn.constName? with
  | some ``Except.ok | some ``Load.ok | some ``SourceSem.Res.ok => pure r.appArg!
  | _ => throwError "{what}: no value at every size"

private theorem distinct_iff : ∀ {xs : List String}, distinct xs = true ↔ xs.Nodup
  | [] => by simp [distinct]
  | x :: xs => by simp [distinct, distinct_iff (xs := xs)]

private theorem insert_distinct {xs ys zs : List String} (outer : distinct (xs ++ zs) = true)
    (middle : distinct ys = true) (apart : ∀ y ∈ ys, y ∉ xs ++ zs) :
    distinct (xs ++ ys ++ zs) = true := by
  rw [distinct_iff] at *
  obtain ⟨x, z, xz⟩ := List.nodup_append.mp outer
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨x, middle, ?_⟩, z, ?_⟩
  · rintro a ha b hb rfl
    exact apart a hb (List.mem_append_left _ ha)
  · rintro a ha b hb rfl
    rcases List.mem_append.mp ha with h | h
    · exact xz _ h _ hb rfl
    · exact apart a h (List.mem_append_right _ hb)

/-- The pinned linker checks all names at once. The fallback runs two checks so
that a spec and a model can share a name. Neither check drops atoms. -/
private inductive KeySpace where
  | all | nonSpec | nonModel
  deriving Lean.ToExpr

private def KeySpace.select (space : KeySpace) (items : List F0.Modules.Symbol) :=
  match space with
  | .all => items
  | .nonSpec => items.filter (·.kind != F0.Modules.Kind.spec)
  | .nonModel => items.filter (·.kind != F0.Modules.Kind.model)

private def atomSymbol (x : String) : F0.Modules.Symbol := ⟨x, .const, x, none⟩

private def atomTail (ls : List Surface.Ident) (after : List String) :=
  ls.map (fun x => atomSymbol x.text) ++ after.map atomSymbol

/-- Keep the linker's map and filter around the variable part, so evaluation
can match its exact expression without first traversing the unknown list. -/
private def linkedKeys (space : KeySpace) (pre after aliases : List String) (ls : List Surface.Ident) :=
  (pre ++ (space.select (atomTail ls after)).map (·.key)) ++ aliases

private theorem link_apart {g : Graph} {T : String} {ls : List Surface.Ident} (space : KeySpace) {xs ys zs : List String}
    (free : fresh g T ls = true)
    (fixed : distinct (xs ++ (ys ++ zs)) = true)
    (known : (xs ++ (ys ++ zs)).all (taken g T).contains = true) :
    ((linkedKeys space xs ys zs ls).eraseDups.length == (linkedKeys space xs ys zs ls).length) = true := by
  suffices h : distinct (linkedKeys space xs ys zs ls) = true by rw [eraseDups_distinct h]; simp
  simp only [fresh, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at free
  have out : ∀ y ∈ ls.map (·.text), y ∉ xs ++ (ys ++ zs) := by
    intro y hy h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    exact Bool.false_ne_true ((free.2 w hw).1.symm.trans (List.all_eq_true.mp known _ h))
  have := insert_distinct fixed free.1 out
  have keep (p : F0.Modules.Symbol → Bool)
      (ok : ∀ x, p (atomSymbol x) = true) : (atomTail ls ys).filter p = atomTail ls ys := by
    apply List.filter_eq_self.mpr
    simp only [atomTail, List.mem_append, List.mem_map]
    rintro a (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) <;> apply ok
  cases space <;> simp only [linkedKeys, KeySpace.select]
  all_goals try rw [keep _ (fun _ => rfl)]
  all_goals simpa [atomTail, atomSymbol, List.map_map, Function.comp_def, List.append_assoc] using this

/-- How the two linkers test for shadowing. A built-in needs the whole
name free. For a bare constructor the rivals depend on its position. -/
private inductive Lookup where
  | builtin | value | type
  deriving Lean.ToExpr

private def rival (key : String) (lookup : Lookup) (a : F0.Modules.Symbol) : Bool :=
  match lookup with
  | .builtin => a.key == key
  | .value => a.key == key && [F0.Modules.Kind.const, .fn].contains a.kind
  | .type => a.key == key && [F0.Modules.Kind.ty].contains a.kind

private theorem different_key {g : Graph} {T key : String} {ls : List Surface.Ident}
    (free : fresh g T ls = true)
    (known : ((taken g T).contains key || builtinNames.contains key) = true)
    (x : Surface.Ident) (hx : x ∈ ls) : x.text ≠ key := by
  simp only [fresh, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at free
  intro h
  subst key
  rw [(free.2 x hx).1, (free.2 x hx).2] at known
  cases known

/-- Reduction checks the prefix of fixed symbols before it reaches the
unknown list. Prove the remaining scan, including the fixed suffix. -/
private theorem no_rival {g : Graph} {T : String} {ls : List Surface.Ident}
    (after : List String) (key : String) (lookup : Lookup) (free : fresh g T ls = true)
    (known : ((taken g T).contains key || builtinNames.contains key) = true)
    (fixed : (after.map atomSymbol).any (rival key lookup) = false) :
    (atomTail ls after).any (rival key lookup) = false := by
  have clear : (ls.map fun x => atomSymbol x.text).any (rival key lookup) = false := by
    refine List.any_eq_false.mpr fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    have diff := different_key free known x hx
    cases lookup <;> simp [rival, atomSymbol, diff]
  simp [atomTail, List.any_append, clear, fixed]

/-- The fallback linker searches both namespaces for a built-in. -/
private theorem builtin_missing {xs : List F0.Modules.Symbol} {key : String}
    (h : xs.any (rival key .builtin) = false) : Link.find xs key = none := by
  have absent (sp : Link.Space) : Link.pick xs sp key = none := by
    apply List.find?_eq_none.mpr
    intro a ha eq
    simp only [Bool.and_eq_true] at eq
    exact List.any_eq_false.mp h a ha eq.2
  simp [Link.find, absent]

/-- A binding can refer to an atom declared after the varying block. The first
match is unchanged because the inserted names cannot match that atom. -/
private theorem fixed_atom {g : Graph} {T : String} {ls : List Surface.Ident}
    (after : List String) (key : String) (free : fresh g T ls = true)
    (known : ((taken g T).contains key || builtinNames.contains key) = true)
    (fixed : (after.map atomSymbol).find? (·.key == key) = some (atomSymbol key)) :
    (atomTail ls after).find? (·.key == key) = some (atomSymbol key) := by
  have clear : (ls.map fun x => atomSymbol x.text).find? (·.key == key) = none := by
    refine List.find?_eq_none.mpr fun a ha => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact fun eq => different_key free known x hx (beq_iff_eq.mp eq)
  simp [atomTail, List.find?_append, clear, fixed]

private def ambiguousAtom (g : Graph) (m T key : String) : Bool :=
  let ls : List Surface.Ident := [⟨key, default⟩]
  fresh g T ls && match readC (withAtoms g m T ls) m with
    | .error (.admission e) => e == "modules: ambiguous name " ++ key
    | _ => false

/-- An imported constructor may be referenced bare without reserving its name
at the entry. Probe all candidate spellings together to avoid a link per name.
Only refuse if the kernel reproduces the ambiguity on a fresh singleton. -/
private def checkConstructors (g : Graph) (m T : String) (graph : Lean.Expr)
    (scopes : List F0.Modules.Scope) : MetaM Unit := do
  let keys := (scopes.dropLast.flatMap (·.unit.symbols)).filterMap fun s =>
    if s.kind == .ctor then some s.key else none
  if keys.isEmpty then return
  let reserved := taken g T ++ builtinNames
  let names := (keys.eraseDups.filter (!reserved.contains ·)).map fun key =>
    (⟨key, default⟩ : Surface.Ident)
  if names.isEmpty then return
  let .error e := prepare (withAtoms g m T names) m | return
  let some x := names.find? (fun x => e == "modules: ambiguous name " ++ x.text) | return
  let test ← mkAppM ``ambiguousAtom #[graph, toExpr m, toExpr T, toExpr x.text]
  if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) test (mkConst ``Bool.true) then
    throwError "admission: fresh {T} atom {x.text} at size 1 fails with {e}"

/-- Split the effective domains around the varying type. Evaluation uses a fact
only when its left side matches the actual linker test. The kernel checks the
closed premises on the fixed names by reduction. -/
private def linkFacts (g : Graph) (m T : String) (graph ls free : Lean.Expr) : MetaM (List Fact) := do
  let .ok scopes := Link.scopes g true | return []
  let some root := scopes.getLast? | return []
  checkConstructors g m T graph scopes
  let models := root.unit.file.ast.items.filterMap fun | .model x => some x | _ => none
  let some model := models.find? (·.name.text == m) | return []
  let .ok entries := F0.Modules.inherited models model models.length | return []
  let blocks := entries.filterMap fun
    | .atoms t xs _ => some (t.text, xs.map (·.text))
    | _ => none
  let before := (blocks.takeWhile (·.1 != T)).flatMap (·.2)
  let after := ((blocks.dropWhile (·.1 != T)).drop 1).flatMap (·.2)
  let pinned := (F0.Modules.scopes g).toOption.bind (·.getLast?)
  let yes ← mkEqRefl (toExpr true)
  let no ← mkEqRefl (toExpr false)
  let mut facts := []
  for space in [KeySpace.all, .nonSpec, .nonModel] do
    let some scope := match space with | .all => pinned | _ => some root
      | continue
    let pre := (space.select scope.visible).map (·.key) ++ before
    let aliases := scope.imports.filterMap (·.alias)
    let proof := mkAppN (mkConst ``link_apart)
      #[graph, toExpr T, ls, toExpr space, toExpr pre, toExpr after, toExpr aliases, free, yes, yes]
    facts := (← Fact.of proof) :: facts
  let suffix := toExpr after
  let tail := mkApp2 (mkConst ``atomTail) ls suffix
  let fixed := after.map atomSymbol
  let visible := root.visible ++ (pinned.map (·.visible)).getD []
  let names := (visible.filter (·.kind == F0.Modules.Kind.ctor)).map (·.key)
  let ctors := names.eraseDups.flatMap fun key => [(key, Lookup.type), (key, Lookup.value)]
  for (key, lookup) in ctors ++ builtinNames.map (·, Lookup.builtin) do
    if fixed.any (rival key lookup) then continue
    let proof := mkAppN (mkConst ``no_rival)
      #[graph, toExpr T, ls, suffix, toExpr key, toExpr lookup, free, yes, no]
    let fact ← Fact.of proof (some key)
    facts := fact :: facts
    if let .builtin := lookup then
      let absent := mkApp3 (mkConst ``builtin_missing) tail (toExpr key) proof
      facts := (← Fact.of absent) :: facts
  if pinned.isSome then
    for key in after do
      let atom := mkApp (mkConst ``atomSymbol) (toExpr key)
      let proof := mkAppN (mkConst ``fixed_atom)
        #[graph, toExpr T, ls, suffix, toExpr key, free, yes, ← mkEqRefl (← mkAppM ``Option.some #[atom])]
      facts := (← Fact.of proof) :: facts
  return facts

/-- A reference to a fixed atom scans every atom declaration for ambiguity.
Fresh labels cannot supply a second match. -/
private theorem fixed_position {g : Graph} {T : String} {ls : List Surface.Ident}
    (x : String) (free : fresh g T ls = true) (fixed : (taken g T).contains x = true) :
    position (· == x) (ls.map (·.text)) = none := by
  simp only [fresh, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at free
  have out := free.2
  clear free
  induction ls with
  | nil => rfl
  | cons y ys ih =>
    have ne : y.text ≠ x := by
      intro h
      subst x
      rw [(out y (by simp)).1] at fixed
      cases fixed
    simp [position, ne, ih (fun z hz => out z (List.mem_cons_of_mem _ hz))]

/-- After the first i successful bindings, including any deferred by an earlier pass. -/
private def prefixEnv (bare env : Env) (i : Nat) (fromModel : Bool) : Env :=
  let done := env.consts.take i
  { bare with modelValue := fromModel, consts := done, waiting := bare.waiting.filter fun x => !done.any (·.1 == x) }

/-- A positive domain has a known first element. Keep the tail symbolic. -/
private theorem domain_head {ls : List Surface.Ident} (env : Env) (d : Nat) (T : String)
    (positive : ls.isEmpty = false)
    (atD : nth env.decls d = some (T, .atoms (ls.map (·.text)))) :
    domainOf env (.data d) = .ok (.lit (.list (.con 0 [] :: (atoms ls.length).tail))) := by
  rw [domainOf_atoms atD, List.length_map]
  cases ls with
  | nil => cases positive
  | cons x xs => simp only [atoms, List.length_cons, List.range_eq_range', List.range'_succ, List.map_cons,
      List.tail_cons]; rfl

/-- Resizing a row of nullary constructors cannot introduce a range.
Only erasure uses the old table. The actual bound check uses the resized one. -/
private theorem erase_resized (defs : Defs) (d N : Nat) (row : List (List Ty)) (t : Ty)
    (place : nth defs d = some row) (blank : row.all (·.isEmpty) = true) :
    erase (setRow (List.replicate N []) defs d) depth t = erase defs depth t :=
  erase_alike (alike_setRow (fun _ h => (List.mem_replicate.mp h).2) place blank) depth t

/-- The original environment proposes the values. Replay the actual loader with
variable labels and prove both equations required by read_atoms. A prefix is
used only if it matches the environment at that point in the loader. -/
private def constantProofs (g : Graph) (T : String) (old : Parts) (d : Nat) (row : List (List Ty))
    (graph ls labels names_ free gs bare env N : Lean.Expr) : MetaM (List (Name × Lean.Expr)) := do
  if old.env.consts.isEmpty then return []
  let tE := toExpr T
  let yes := mkConst ``Bool.true
  let blankRow := toExpr ([] : List Ty)
  let reserved := taken g T
  let mut facts := []
  for (owner, decl) in old.env.decls do
    if owner == T then continue
    let .atoms fixed := decl | continue
    for x in fixed do
      if reserved.contains x then
        let proof := mkAppN (mkConst ``fixed_position) #[graph, tE, ls, toExpr x, free, ← mkEqRefl yes]
        facts := (← Fact.of proof) :: facts
  let givenEnv ← mkAppM ``reenv #[tE, labels, bare]
  for i in [:old.env.consts.length] do
    -- constPass sets modelValue for the current binding, independently of the
    -- completed prefix. The same domain theorem holds in both environments.
    for fromModel in [false, true] do
      let stage := mkApp4 (mkConst ``prefixEnv) givenEnv env (mkRawNatLit i) (toExpr fromModel)
      let target ← mkAppM ``nth #[← mkAppM ``Env.decls #[stage], mkRawNatLit d]
      let proof := mkAppN (mkConst ``domain_head) #[ls, stage, mkRawNatLit d, tE, names_, ← mkEqRefl target]
      facts := (← Fact.of proof) :: facts
  let same ← constantFact givenEnv gs
  let (_, loaded) ← reduce facts same.right
  let consts ← mkEqTrans same.proof loaded
  let defs := toExpr old.defs
  let index := mkRawNatLit d
  let resized ← mkAppM ``setRow #[← mkAppM ``List.replicate #[N, blankRow], defs, index]
  let eraseFacts ← old.env.consts.mapM fun (_, t, _) => do
    let proof := mkAppN (mkConst ``erase_resized) #[defs, index, N, toExpr row, toExpr t,
      ← mkEqRefl (← mkAppM ``nth #[defs, index]), ← mkEqRefl yes]
    Fact.of proof
  let (_, bounded) ← reduce eraseFacts (← mkAppM ``constBounds #[resized, gs, ← mkAppM ``Env.consts #[env]])
  return [(`consts, consts), (`bounded, bounded)]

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

private theorem listLink_eq : Wide.linkModel = ListLink.Wide.linkModel listCtor.val :=
  ListLink.Wide.linkModel.same.trans (congrArg ListLink.Wide.linkModel listCtor.property)

private def compiledProof (p : Lean.Expr) : MetaM Lean.Expr := do
  let goal ← mkFreshExprMVar p
  let r ← goal.mvarId!.rewrite p (mkConst ``listLink_eq)
  mkEqMPR r.eqProof (← evaluated r.eNew)

/-- For diagnostics only. Stop when the compiler actually asks to enumerate
all subsets of the varying type. A field of this type or a binder in an
unreached function is not enough. -/
private def probeDomain (d N : Nat) (env : Env) (t : Ty) : M Core := do
  if let .set (.data i) := t then
    if Nat.beq i d then throw (.frame "varying set binder")
  domain d N env t

/-- On failure, recover the particular equation that `evaluated` left to
the kernel. Never use the probe to prove an equation or change a verdict. -/
private def readFailure (proof : Lean.Expr) (T : String) (err : Exception) : MetaM Unit := do
  let env ← getEnv
  let .error (.appTypeMismatch _ ctx app ..) := Kernel.check env (← getLCtx) proof | throw err
  unless app.isAppOfArity ``id 2 do throw err
  let some (_, lhs, _) := app.appFn!.appArg!.eq? | throw err
  if lhs.isAppOf ``constants then
    throwError "reader: cannot establish constant bindings for every fresh list of {T}"
  let probe := lhs.replace fun e =>
    if e.isConstOf ``domain then some (mkConst ``probeDomain) else none
  if probe != lhs then
    let .ok result := Kernel.whnf env ctx probe | throw err
    if result.isAppOf ``Load.gap then
      let .ok why := Kernel.whnf env ctx result.appArg! | throw err
      if why == mkApp (mkConst ``SourceSem.Gap.frame) (toExpr "varying set binder") then
        throwError "reader: Set<{T}> binder exceeds the binder budget at larger sizes"
  throw err

/-- The theorem with these arguments. Each hypothesis that is not among them is left to the kernel. -/
private def fill (thm : Name) (known : List (Name × Lean.Expr)) : MetaM Lean.Expr := do
  let mut proof := mkConst thm
  let mut type := (← getConstInfo thm).type
  while type.isForall do
    let .forallE x t b _ := type | unreachable!
    let arg ← match known.lookup x with
      | some e => pure e
      | none => if thm == ``read_atoms && x == `compiled then compiledProof t else evaluated t
    proof := mkApp proof arg
    type := b.instantiate1 arg
  pure proof

/-- Use the positive size only for the exact compiled nonemptiness test. All other
assumptions still have to evaluate to true with the size as a variable. -/
private def checkAssumptions (p ls N names : Lean.Expr) : Nat → List Nat → MetaM Lean.Expr
  | i, [] => mkAppM ``checked_nil #[p, mkRawNatLit i]
  | i, f :: fs => do
    let rest ← checkAssumptions p ls N names (i + 1) fs
    let fn := mkRawNatLit f
    let body ← mkAppM ``nth #[← mkAppM ``Prog.funcs #[p], fn]
    let expected ← mkAppM ``some #[mkApp (mkConst ``populated) N]
    let args := [(`p, p), (`i, mkRawNatLit i), (`f, fn), (`fs, toExpr fs), (`rest, rest)]
    if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) body expected then
      let first ← fill ``populated_true [(`p, p), (`f, fn), (`ls, ls), (`names, names)]
      fill ``checked_cons ((`first, first) :: args)
    else
      fill ``checked_cons args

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

/-- Refer to the evaluator's entire result without quoting each initial state.
The equation in `today_of` still requires a successful run and a nonempty list. -/
private def initialValues : Run → List V
  | .done vs _ => vs
  | .gap _ => []

private def started : Run → Bool
  | .done (_ :: _) false => true
  | _ => false

private theorem started_iff {r : Run} :
    started r = true ↔ ∃ v vs, r = .done (v :: vs) false := by
  cases r with
  | gap => simp [started]
  | done vs fault => cases vs <;> cases fault <;> simp [started]

private theorem start_eq {r : Run} (h : started r = true) :
    r = .done (initialValues r) false := by
  obtain ⟨_, _, rfl⟩ := started_iff.mp h
  rfl

private theorem start_some {r : Run} (h : started r = true) :
    (initialValues r).isEmpty = false := by
  obtain ⟨_, _, rfl⟩ := started_iff.mp h
  rfl

private theorem start_any {p k env d a xs}
    (domain : elements (eval p k env d) = .ok xs) (ne : xs.isEmpty = false)
    (each : ∀ v, started (run p k (v :: env) a) = true) :
    started (run p (k+1) env (.any d a)) = true := by
  change started (Run.after (elements (eval p k env d)) (runs fun v => run p k (v :: env) a)) = true
  rw [domain, Run.after]
  clear domain
  induction xs with
  | nil => cases ne
  | cons x xs ih =>
    obtain ⟨v, vs, e⟩ := started_iff.mp (each x)
    rw [runs, e]
    cases xs with
    | nil => rfl
    | cons y ys =>
      obtain ⟨_, _, h⟩ := started_iff.mp (ih rfl)
      rw [h]
      rfl

private theorem start_let {p k env e a v}
    (bound : eval p k env e = .ok v) (body : started (run p k (v :: env) a) = true) :
    started (run p (k+1) env (.let_ e a)) = true := by
  change started (Run.after (eval p k env e) fun x => run p k (x :: env) a) = true
  rw [bound]
  exact body

private theorem start_call {p : Prog} {i a} (atIndex : nth p.acts i = some a)
    (body : started (run p (budget - 1) [] a) = true) :
    started (run p budget [] (.call i [])) = true := by
  change started (rnCall p (interp p (budget - 1)) [] i []) = true
  simp only [rnCall, atIndex]
  exact body

/-- A uniform proof for every choice avoids reducing the Cartesian product.
If a branch needs a particular choice, evaluate the enclosing run as before. -/
private def startProof (p env : Lean.Expr) (fuel : Nat) (act : Act) : MetaM Lean.Expr := do
  let direct := do
    let r := mkApp4 (mkConst ``run) p (mkRawNatLit fuel) env (toExpr act)
    let ok := mkApp (mkConst ``started) r
    unless (← head ok).isConstOf ``Bool.true do throwError "init did not give a nonempty, fault-free start"
    evaluated (← mkEq ok (mkConst ``Bool.true))
  let k+1 := fuel | direct
  let args := [(`p, p), (`env, env), (`k, mkRawNatLit k)]
  let ev := fun e => mkApp4 (mkConst ``eval) p (mkRawNatLit k) env (toExpr (e : Core))
  match act with
  | .let_ e a =>
    let v ← value "init binding" (ev e)
    let body ← startProof p (← mkAppM ``List.cons #[v, env]) k a
    fill ``start_let ((`e, toExpr e) :: (`a, toExpr a) :: (`v, v) :: (`body, body) :: args)
  | .any d a =>
    try
      let xs ← value "init domain" (mkApp (mkConst ``elements) (ev d))
      unless (← head xs).isAppOf ``List.cons do throwError "empty init domain"
      let each ← withLocalDeclD `v (mkConst ``V) fun v => do
        let body ← startProof p (← mkAppM ``List.cons #[v, env]) k a
        mkLambdaFVars #[v] body
      fill ``start_any ((`d, toExpr d) :: (`a, toExpr a) :: (`xs, xs) :: (`each, each) :: args)
    catch _ => direct
  | _ => direct

/-- See the head of this file. -/
elab "family_read " p:ident path:str model:str T:str : command => liftTermElabM do
  let (m, T) := (model.getString, T.getString)
  let g ← graphAt path.getString
  unless varies g m T do throwError "model {m} does not give {T} its atoms once"
  let ns := p.getId
  -- Today's reader, on the source and at a size that marks the atoms of `T`.
  let old ← partsOf g m
  let (n, new) ← markedParts g m T
  -- A mismatch rules out reusing the original bindings. Agreement proves
  -- nothing by itself: constantProofs still checks every fresh list.
  if toExpr old.env.consts != toExpr new.env.consts then
    throwError "constants: bindings change when resizing {T}"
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
    let facts := (← factsOf some_ free) ++ (← linkFacts g m T graph ls free)
    let (v, p) ← reduce facts (← mkAppM ``prepare #[← mkAppM ``withAtoms #[graph, mE, tE, ls], mE])
    unless v.isAppOf ``Except.ok do throwError "admission: {v}"
    pure p
  declare (ns ++ `admitted) (← inferType proof) proof true
  let admitted (ls some_ free : Lean.Expr) : MetaM Fact := do
    let p := mkApp3 (mkConst (ns ++ `admitted)) ls some_ free
    Fact.of (← mkExpectedTypeHint p (← instantiateMVars (← inferType p)).headBeta)
  -- Use the same checked equation for the original model and for arbitrary names.
  let [own] := domains g m T | throwError "atoms"
  let original ← admitted (toExpr own) (← mkEqRefl (toExpr false)) (← mkEqRefl yes)
  let (origPlan, origFilters) ← both (← value "admission" original.right)
  let origPending ← fill ``pending_original [(`g, graph), (`m, mE), (`T, tE), (`old, toExpr own),
    (`plan, origPlan), (`fs, origFilters), (`planned, original.proof)]
  let proof ← underNames fun ls some_ free => do
    let g' ← mkAppM ``withAtoms #[graph, mE, tE, ls]
    let plan ← admitted ls some_ free
    let holds (e v : Lean.Expr) : MetaM Lean.Expr := do
      -- Both descriptions first match on the admission we just proved.
      let (_, p) ← reduce [plan] e (stuck := true)
      mkExpectedTypeHint p (← mkEq e v)
    let same ← holds (← mkAppM ``pendingOf #[g', mE]) (← mkAppM ``Loading.Plan.pending #[origPlan])
    mkAppM ``And.intro #[← holds (← mkAppM ``describes #[g', mE, scope, settings, coverage]) yes,
      ← mkEqTrans same (← mkEqSymm origPending)]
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
    let was ← stages original.right
    let now ← stages planned.right
    let ds ← value "declarations" (← mkAppM ``declsOf #[was[5]!, was[6]!])
    let gs ← value "constants" (← mkAppM ``givens #[now[5]!, now[6]!])
    let names ← withLocalDeclD `g (mkConst ``Given) fun g => do
      mkAppM ``List.map #[← mkLambdaFVars #[g] (← mkAppM ``Given.name #[g]), gs]
    let bare ← value "names" (← mkAppM ``unreserved #[← mkAppM ``envOf #[now[5]!, gs, ds], names])
    let resolved ← constantFact bare gs
    let env ← value "constants" (if old.env.consts.isEmpty then resolved.left else resolved.right)
    let bindings ← constantProofs g T old d row graph ls labels names_ free gs bare env N
    let (P, K) := (mkApp program N, mkApp constraints N)
    let known := bindings ++ [(`g, g'), (`m, mE), (`plan, now[0]!), (`fs, now[1]!),
      (`x, now[2]!), (`all, now[3]!), (`model, now[4]!), (`ds, ds), (`gs, gs), (`bare, bare), (`env, env), (`planned, planned.proof),
      (`T, tE), (`d, mkRawNatLit d), (`ls, labels), (`N, N),
      (`R, toExpr old.rows), (`row, toExpr row), (`defs, toExpr old.defs), (`p, P), (`init, start), (`more, toExpr new.more), (`vs, vs),
      (`asms, toExpr new.asms), (`checked, ← checkAssumptions (← mkAppM ``Program.prog #[P]) ls N names_ 0 new.asms),
      (`ks, K), (`distinct_, ← mkAppM ``And.left #[named]), (`free, ← mkAppM ``And.right #[named]),
      (`count, ← mkAppM ``count_names #[ls]), (`start, run_), (`some_, some_)]
    mkLambdaFVars xs (← fill ``read_atoms known)
  try
    declare (ns ++ `reads) readsAs proof true
  catch err =>
    readFailure proof T err
  -- Today's reader, at the size of the source.
  let size := mkRawNatLit own.length
  let (P, K) := (mkApp program size, mkApp constraints size)
  let begin_ ← mkAppM ``run #[← mkAppM ``Program.prog #[P], mkConst ``budget, toExpr ([] : List V),
    mkApp2 (mkConst ``Act.call) start (toExpr ([] : List Core))]
  let a ← ofOption "init" (nth old.program.prog.acts old.init)
  let prog ← mkAppM ``Program.prog #[P]
  let body ← startProof prog (toExpr ([] : List V)) (budget - 1) a
  let ok ← fill ``start_call [(`p, prog), (`i, start), (`a, toExpr a), (`body, body)]
  let vs := mkApp (mkConst ``initialValues) begin_
  let args : List (Name × Lean.Expr) := [(`g, graph), (`m, mE), (`T, tE), (`P, program), (`K, constraints), (`init, start),
    (`old, toExpr own), (`vs, vs), (`v, mkConst (ns ++ `varies)), (`reads, mkConst (ns ++ `reads)),
    (`start, mkApp2 (mkConst ``start_eq) begin_ ok), (`some, mkApp2 (mkConst ``start_some) begin_ ok)]
  let proof ← fill ``today_of args
  let read ← mkAppM ``readC #[graph, mE]
  let starts ← mkAppM ``compact #[vs]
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
