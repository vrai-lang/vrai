import ModuleWalk
import F0Input

namespace F0.Modules
open Surface

def Scope.rename (s : Scope) (x : Ident) (kind : Kind) : Check Ident := do
  let some sym := s.unit.symbols.find? fun a => a.key == x.text && a.kind == kind
    | throw ("unknown declaration " ++ x.text)
  return { x with text := sym.target }

-- Resolve field types in the declaring file, before visiting any bodies.
-- A nested alias keeps the canonical name of its target across imports.
def collectTypes (all : List Scope) : Check Types := do
  let mut ts : Types := { names := typeNames all }
  for s in all do
    s.plainOptions
    let fields := fun (owner : String) (fs : List FieldDecl) =>
      fs.mapM fun f => do pure (owner, f.name.text, hint (← walk.ty s f.ty))
    for item in s.unit.file.ast.items do
      match item with
      | .type t =>
        let x ← s.rename t.name .ty
        match t.def_ with
        | .alias ty => ts := { ts with aliases := (x.text,hint (← walk.ty s ty)) :: ts.aliases }
        | .variant cs =>
          for c in cs do
            if let .named fs := c.payload then
              let id ← s.rename c.name .ctor
              ts := { ts with fields := (← fields id.text fs) ++ ts.fields }
        | .atoms => pure ()
      | .struct st =>
        let x ← s.rename st.name .ty
        ts := { ts with fields := (← fields x.text st.fields) ++ ts.fields }
      | .const c =>
        let x ← s.rename c.name .const
        ts := { ts with consts := (x.text,hint (← walk.ty s c.ty)) :: ts.consts }
      | _ => pure ()
  let ctors := all.flatMap fun s => s.unit.symbols.filter (·.kind == .ctor)
  return { ts with constructors := ctors }

def Scope.function (s : Scope) (f : FnItem) : Check FnItem := do
  require f.typeParams.isEmpty "generic function"
  let (params,env) ← walk.params s f.params
  let env := if f.selfParam.isSome then env.bind "self" else env
  let name ← if s.receiver.isSome then pure f.name else s.rename f.name .fn
  let ret ← walk.ty s f.ret
  return { f with name, params, ret, body := ← walk.block (env.expecting (hint ret)) f.body }

def Scope.fields (s : Scope) (fs : List FieldDecl) : Check (List FieldDecl) :=
  fs.mapM fun f => do pure { f with ty := ← walk.ty s f.ty }

def Scope.ctor (s : Scope) (c : CtorDecl) : Check CtorDecl := do
  let payload ← match c.payload with
    | .none => pure Payload.none
    | .positional ts => Payload.positional <$> ts.mapM (walk.ty s)
    | .named fs => Payload.named <$> s.fields fs
  return { c with name := ← s.rename c.name .ctor, payload }

def key : ModelEntry → String
  | .atoms n .. => "atoms:" ++ n.text
  | .const n .. => "const:" ++ n.text
  | .set k .. => k.text
  | .spec .. => "spec"
  | .refines .. => "refines"
  | .type .. => "type"

def Scope.setting (s : Scope) : ModelEntry → Check ModelEntry
  | .set k v pos => do
    if ["init","next"].contains k.text then
      let .mk (.path p) loc := v | throw "expected action path"
      return .set k (.mk (.path (← s.path p [.fn])) loc) pos
    if k.text == "symmetry" then
      let .mk (.seq xs) loc := v | throw "expected symmetry list"
      let values ← xs.mapM fun
        | .mk (.path p) atPos => do pure (Expr.mk (.path (← s.path p [.ty])) atPos)
        | _ => throw "expected symmetry type"
      return .set k (.mk (.seq values) loc) pos
    return .set k (← walk.expr s v) pos
  | .const x e pos => do
    let id ← s.rename x .const
    let ty := (s.types.consts.lookup id.text).getD .unknown
    return .const id (← walk.expr (s.expecting ty) e) pos
  | .refines rs pos => do
    let refs ← rs.mapM fun r => do
      pure { r with spec := ← s.path r.spec [.spec], map := ← s.path r.map [.fn] }
    return .refines refs pos
  | .atoms x xs pos => do return .atoms (← s.rename x .ty) xs pos
  | .type .. | .spec .. => throw "unsupported binding"

def inherited (models : List ModelItem) (m : ModelItem) : Nat → Check (List ModelEntry)
  | 0 => throw "cyclic model base"
  | n+1 => do
    let own := m.entries.map key
    distinct own "duplicate model setting"
    let some base := m.base | return m.entries
    let some parent := models.find? (·.name.text == base.text) | throw "unresolved model base"
    let prior ← inherited models parent n
    let prior := prior.filter fun e =>
      !(own.contains "spec" && ["init","next","fairness"].contains (key e) && !own.contains (key e))
    return m.entries.foldl (fun es e =>
      if es.any (key · == key e) then es.map fun old => if key old == key e then e else old
      else es ++ [e]) prior

-- Item positions name their source file. Model entries need their own
-- provenance because an imported spec and a given can come from different files.
structure Result where
  original : Graph
  graph : Graph
  files : List String
  entries : List String
  specs : List (String × SpecItem)
  typeArguments : List (String × String × TypeExpr)

def resolve (g : Graph) (name : String) : Check Result := do
  let all ← scopes g
  let types ← collectTypes all
  let all := all.map fun s => { s with types }
  let some root := all.getLast? | throw "missing entry"
  let models := root.unit.file.ast.items.filterMap fun | .model m => some m | _ => none
  require (models.map (·.name.text) == g.models) "model index"
  let some model := models.find? (·.name.text == name) | throw "unknown model"
  let es ← inherited models model models.length
  let domains := es.filterMap fun | .atoms t xs _ => some (t.text,xs) | _ => none
  for (t,_) in domains do
    require (root.unit.file.ast.items.any fun
      | .type ⟨x,[],.atoms,_⟩ => x.text == t
      | _ => false) "invalid atom domain"
  let atoms := domains.flatMap fun (_,xs) => xs.map fun x => Symbol.mk x.text .const x.text none
  distinct ((root.visible ++ atoms).map (·.key) ++ root.imports.filterMap (·.alias)) "ambiguous atom"
  let root := { root with visible := root.visible ++ atoms }
  let all := all.map fun s => if s.unit.file.path == g.entry then root else s
  let mut items : List (String × Item) := []
  let mut specs : List (String × SpecItem) := []
  let mut bindings : List (String × ModelEntry) := []
  let mut aliases : List (String × String × TypeExpr) := []
  for s in all do
    for e in s.imports do
      let some dst := all.find? (·.unit.file.path == e.dest.file.path) | throw "unknown import"
      for arg in e.site.givens do
        match arg with
        | .const x value pos =>
          let id ← dst.rename x .const
          bindings := (e.source, .const id (← walk.expr s value) pos) :: bindings
        | .type x ty _ =>
          let id ← dst.rename x .ty
          aliases := (id.text, e.source, ← walk.ty s ty) :: aliases
  distinct (aliases.map (·.1)) "duplicate type argument"
  for s in all do
    let file := s.unit.file.path
    for i in s.unit.file.ast.items do
      match i with
      | .use _ | .model _ => pure ()
      | .spec spec =>
        distinct (spec.entries.map key) "duplicate spec setting"
        require (spec.entries.all fun e => ["init","next","fairness"].contains (key e)) "spec setting"
        require (["init","next"].all fun k => (spec.entries.map key).contains k) "missing spec setting"
        let spec := { spec with name := ← s.rename spec.name .spec,
                                entries := ← spec.entries.mapM s.setting }
        specs := (file, spec) :: specs
      | .const c =>
        let id ← s.rename c.name .const
        if let some value := c.value then
          bindings := (file, .const id (← walk.expr s value) c.span) :: bindings
        items := (file, .const { c with name := id, ty := ← walk.ty s c.ty, value := none }) :: items
      | .type t =>
        let id ← s.rename t.name .ty
        let replacement := aliases.find? (·.1 == id.text)
        let body ← match t.def_, replacement with
          | .atoms, some (_,_,ty) => pure (TypeDef.alias ty)
          | _, some _ => throw "non-abstract type argument"
          | .atoms, none => do
            require (domains.any (·.1 == id.text)) "unbound abstract type"
            pure .atoms
          | .variant cs, none => TypeDef.variant <$> cs.mapM s.ctor
          | .alias ty, none => TypeDef.alias <$> walk.ty s ty
        items := (file, .type { t with name := id, def_ := body }) :: items
      | .struct st =>
        let st := { st with name := ← s.rename st.name .ty, fields := ← s.fields st.fields }
        items := (file, .struct st) :: items
      | .impl b =>
        let ty ← s.rename b.ty .ty
        let env := { s with receiver := some ty.text }
        items := (file, .impl { b with ty, items := ← b.items.mapM env.function }) :: items
      | .fn f => items := (file, .fn (← s.function f)) :: items
      | _ => throw "unsupported declaration"
  let mut entries := bindings.reverse
  for e in es do
    match e with
    | .spec p _ =>
      require (!es.any fun x => ["init","next","fairness"].contains (key x)) "conflicting spec"
      let (sym,_,tail) ← root.symbol p
      require (tail.isEmpty && sym.kind == .spec) "expected spec"
      let some (file,spec) := specs.find? (·.2.name.text == sym.target) | throw "unknown spec"
      entries := entries ++ spec.entries.map (file, ·)
    | _ => entries := entries ++ [(g.entry, ← root.setting e)]
  distinct (entries.map fun e => key e.2) "duplicate binding"
  for (_,i) in items do
    if let .const c := i then
      require (entries.any fun (_,e) => key e == "const:" ++ c.name.text) "unbound constant"
  let flat := { model with base := none, entries := entries.map (·.2) }
  let out := items.reverse ++ [(g.entry, Item.model flat)]
  let unit := { root.unit.file with ast := ⟨out.map (·.2)⟩ }
  let graph := { g with files := [unit], models := [name], lowered := [] }
  return ⟨g, graph, out.map (·.1), entries.map (·.1), specs.reverse, aliases.reverse⟩

-- Preserve both equations. In particular this does not assert a successful
-- load on the unmodified, multi-file graph.
structure Loaded (g : Graph) (m : String) where
  result : Result
  resolved : resolve g m = .ok result
  ctx : SourceSem.Ctx
  starts : List SourceSem.Val
  ready : SourceSem.load result.graph m = .ready ctx starts

def loaded (g : Graph) (m : String) : Option (Loaded g m) :=
  match h : resolve g m with
  | .error _ => none
  | .ok r => (F0.loaded r.graph m).map fun p => ⟨r, h, p.val.1, p.val.2, p.property⟩

end F0.Modules
