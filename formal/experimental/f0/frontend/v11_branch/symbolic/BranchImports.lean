import V11Temporal

/-! A separate, restricted linking relation for branching properties.
Reuse the v1.1 scope and expression walkers without changing either
existing linker or its accepted inputs. -/
namespace F0.V11.BranchImports
open Surface
open F0.Modules (Scope Check require inherited key)

def operators : List String :=
  ["possibly", "possibly_fair", "possibly_next", "always_branch", "inevitably", "potentially_always"]

/-- Extend the v1.1 walk only inside a temporal definition. Keep the
bound exactly where it was written, including nested bounds. -/
def temporal : Nat → F0.Modules.Walker
  | 0 => Link.walker 0
  | n + 1 =>
    ⟨fun s => fun
      | .mk (.within k b) pos => do return .mk (.within k (← (temporal n).block s b)) pos
      | .mk (.path ⟨[x], loc⟩) pos => do
        let p : Path := ⟨[x], loc⟩
        if operators.contains x.text then
          require (!s.locals.contains x.text) "shadowed operator"
          return .mk (.path p) pos
        return .mk (.path (← Link.valuePath s p)) pos
      | .mk k pos => do return .mk (← Link.kind (temporal n) s k) pos,
     fun s t => Link.visitType (temporal n) s t, fun s b => Link.visitBlock (temporal n) s b⟩

/-- Only a formula body can refer to an unqualified branching operator.
Keep its spelling through the walk. The formula reader must still accept
the operator and its arguments. Reject a competing declaration. -/
def function (s : Scope) (f : FnItem) : Check FnItem := do
  if SourceSem.typeName? f.ret != some "Temporal" then return ← Link.function s f
  require (f.typeParams.isEmpty && f.params.isEmpty && f.selfParam.isNone) "temporal parameters"
  require (operators.all fun op => (Link.find s.visible op).isNone &&
    !s.imports.any (fun e => e.alias == some op)) "ambiguous operator"
  let name ← if s.receiver.isSome then pure f.name else s.rename f.name .fn
  let ret ← Link.walk.ty s f.ret
  let env := (Link.typed s ret).expecting (Link.hint ret)
  let body ← (temporal Link.depth).block env f.body
  return { f with name, ret, body }

def declaration (s : Scope) : Item → Check (Option Item)
  | .use u => do
    require u.givens.isEmpty "parameterized import"
    return none
  | .model _ => return none
  | .struct st => do
    return some (.struct { st with name := ← s.rename st.name .ty, fields := ← Link.fieldDecls s st.fields })
  | .impl b => do
    let owner ← s.rename b.ty .ty
    let fs ← b.items.mapM (function { s with receiver := some owner.text })
    return some (.impl { b with ty := owner, items := fs })
  | .fn f => do return some (.fn (← function s f))
  | _ => throw "unsupported imported declaration"

def lower (g : Graph) (m : String) : Check Graph := do
  require (g.files.length > 1) "expected a source with imports"
  if let .ok _ := Link.link g m then throw "already linked"
  let all ← Link.scopes g
  let types ← Link.collectTypes all
  let all := all.map fun s => { s with types }
  let some root := all.getLast? | throw "no root"
  let models := root.unit.file.ast.items.filterMap fun | .model model => some model | _ => none
  require (models.map (·.name.text) == g.models) "model index"
  let some model := models.find? (·.name.text == m) | throw "unknown model"
  let es ← inherited models model models.length
  require (es.all fun | .set .. => true | _ => false) "unsupported model entry"
  let entries ← es.mapM (Link.setting root)
  F0.Modules.distinct (entries.map key) "duplicate binding"
  let mut items := []
  for s in all do
    for item in s.unit.file.ast.items do
      if let some linked ← declaration s item then items := linked :: items
  let flat := Item.model { model with base := none, entries }
  let unit := { root.unit.file with ast := ⟨items.reverse ++ [flat]⟩ }
  return { g with files := [unit], models := [m], lowered := [] }

/-- A claim on the linked graph, together with its exact derivation from
the requested source. The correspondence to the engine is external. -/
def Via (g : Graph) (m : String) (claim : Graph → Prop) : Prop :=
  ∃ flat, lower g m = .ok flat ∧ claim flat

end F0.V11.BranchImports
