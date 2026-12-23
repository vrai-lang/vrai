import ConstraintStep

/-! Read the `constraints` of a selected model from the bound source graph.

The canonical reader refuses a model that has them. This reader removes only
those entries from the graph the frame is read from, keeps the canonical
positions of every entry, and resolves each occurrence to a checked predicate.
A model without the setting goes to the canonical reader unchanged. -/

namespace F0.Constrained
open Surface SourceSem Frontend Loading
open SourceDraft (Constraint)

def isFilter : ModelEntry → Bool
  | .set k .. => k.text == "constraints"
  | _ => false

def strip (g : Graph) (m : String) : Graph :=
  { g with files := g.files.map fun f =>
    { f with ast := { items := f.ast.items.map fun
      | .model x => .model (if x.name.text == m then
          { x with entries := x.entries.filter (!isFilter ·) } else x)
      | x => x } } }

/-- One resolved occurrence: its setting position and the method it names. -/
structure Filter where
  position : Nat
  name : String

/-- The Rust lowering asks for `fn(self) -> Bool` on the state type. -/
def resolve (items : List Item) (owner : String) (position : Nat) (e : Expr) :
    Except String Filter := do
  let some (o,n) := pair e | throw "constraint path"
  unless o.text == owner do throw "constraint owner"
  let f ← methodAt items o.text n.text
  unless f.kind == .fn && f.selfParam.any (·.mode == .move) &&
      typeName? f.ret == some "Bool" do throw "constraint signature"
  return ⟨position,n.text⟩

/-- Follows `Loading.prepare` for every remaining entry: the same linker,
model composition, refinement requests and validator. `terminal`,
`step_constraints` and unknown settings are still refused by `validate`. -/
def prepare (g : Graph) (m : String) : Except String (Plan × List Filter) := do
  let linked ← Integrated.modules g m
  let flat ← Integrated.models linked m
  let .ok (_,items) := entryItems flat | throw "unit"
  let .ok model := selectModel m items | throw "selection"
  let es := model.entries
  match es.zipIdx.filter (isFilter ·.1) with
  | [] => return (← Loading.prepare g m, [])
  | [(.set _ (.mk (.seq xs) _) _,i)] =>
    if xs.isEmpty then throw "empty constraints"
    let owner ← endpoints items es
    let filters ← xs.mapM (resolve items owner i)
    let rest := es.filter (!isFilter ·)
    let refs := es.zipIdx.filterMap fun
      | (.refines rs _,i) => some (rs,i)
      | _ => none
    let pending ← match refs with
      | [] => pure []
      | [(rs,i)] => do
        if rs.isEmpty then throw "empty refinement"
        let .ok r := Modules.resolve g m | throw "refinement link"
        rs.mapM (obligation items r.specs owner i)
      | _ => throw "duplicate refinement setting"
    validate items (rest.filter fun | .refines .. => false | _ => true)
    return (⟨g,flat,⟨(view (strip flat m) m rest).graph,partition es⟩,pending⟩,filters)
  | _ => throw "constraints setting"

/-- The predicate body comes from the elaborated frame of this same read. -/
def attach (c : Canonical.Context) (f : Filter) : Except String Constraint :=
  match c.ctx.frame.methods.filter (·.name.text == f.name) with
  | [m] => .ok (.state ("constraints",f.position) (holds c m.body))
  | _ => .error "constraint method"

/-- Every name a bare word can mean. RFD0001 picks a constructor by the expected
type, and the signed `resolveName` takes the first of that name. A constrained
model may not depend on the difference, so its names must be distinct. -/
def names (f : SourceSem.Frame) : List String :=
  f.consts.map (·.1) ++ f.variants.flatMap (·.2) ++ f.domains.flatMap (·.2)

/-- Every declared constant has a type with rules here, nested types included. -/
def constants (c : Canonical.Context) : Bool :=
  match records c with
  | .ok ds => c.ctx.frame.constTys.all fun (_,t) =>
    match Eval.bounded c.ctx ds Eval.typeDepth t with
    | .ok _ => true
    | _ => false
  | _ => false

structure Context where
  base : Canonical.Context
  filters : List Constraint

def read (g : Graph) (m : String) : Except Canonical.Refusal Context :=
  let paths := g.files.map (·.path)
  if !(paths.contains g.entry && decide paths.Nodup &&
      g.models.contains m && decide g.models.Nodup) then .error (.admission "graph identity") else
  match prepare g m with
  | .error e => .error (.admission e)
  | .ok (_,[]) => (Canonical.read g m).map (⟨·,[]⟩)
  | .ok (p,f::fs) =>
    match Eval.load p m with
    | .gap e => .error (.gap e)
    | .stop e => .error (.stop e)
    | .ready _ [] => .error (.stop .emptyStart)
    | .ready ctx xs =>
      let c : Canonical.Context := ⟨p,m,ctx,xs⟩
      if !constants c then .error (.admission "constant type") else
      if !decide (names ctx.frame).Nodup then .error (.admission "ambiguous name") else
      match (f::fs).mapM (attach c) with
      | .error e => .error (.admission e)
      | .ok ks => .ok ⟨c,ks⟩

end F0.Constrained
