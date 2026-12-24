import LoadingBounds

namespace F0.Loading
open SourceSem Surface

/-- Materialize declarations after constants, including non-state records. -/
def declarations (p : Plan) (ctx : Ctx) : Res (List StructItem) := do
  let (_,items) ← entryItems p.view.graph
  mapM' (fun (st : StructItem) => do
    let fs ← mapM' (fun (d : FieldDecl) => do
      pure { d with ty := ← expand ctx.frame.aliases 64 d.ty }) st.fields
    pure { st with fields := ← fields ctx fs }) (structs items)

/-- For reached literals, check fields against the exact destination
declaration. Unknown types never succeed by having an empty container. -/
def valueAt (ctx : Ctx) (ds : List StructItem) : Nat → TypeExpr → Val → Res Unit
  | 0, _, _ => .gap .fuel
  | n+1, t, v => do
    if let .mk (.path p []) _ := t then
      if let some st := recordAt ds ctx.frame.state.name.text p then
        let .record name ns vs := v | .gap (.frame "expected record")
        unless name == st.name.text && ns == st.fields.map (·.name.text) &&
            vs.toList.length == ns.length do .gap (.frame "record identity")
        let _ ← mapM' (fun (d,w) => valueAt ctx ds n d.ty w) (st.fields.zip vs.toList)
        return ()
    if let .mk (.path ⟨[k],_⟩ [a]) _ := t then
      if let .mk (.path p []) _ := a then
        if (recordAt ds ctx.frame.state.name.text p).isSome then
          let xs ← match k.text,v with
            | "Set",.set xs | "Seq",.seq xs => pure xs
            | _,_ => Res.gap (.frame "record collection")
          let _ ← mapM' (valueAt ctx ds n a) xs.toList
          return ()
    let some ty := ofType ctx t | .gap (.frame "field type")
    let _ ← narrowV ctx ty v
    unless ← checkValue ctx .range SourceSem.checkDepth ty v do .gap (.frame "field range")

def literal (ctx : Ctx) (ds : List StructItem) (env : Env) : Nat → Expr → Res Val
  | 0, _ => .gap .fuel
  | n+1, .mk (.struct p [] fs none) s => do
    let some st := recordAt ds ctx.frame.state.name.text p | .gap (.construct "record type" s)
    let written ← mapM' (fun (id,v) => do
      let w ← match v with
        | some e => literal ctx ds env n e
        | none => resolveName ctx env id.text
      pure (id.text,w)) fs
    let values ← mapM' (fun d => do
      let w ← opt "missing field" (Ident.lookup d.name.text written)
      valueAt ctx ds 32 d.ty w
      pure w) st.fields
    pure (.record st.name.text (st.fields.map (·.name.text)) (.ofList values))
  | _+1, e => eval budget ctx env e

def startBody (ctx : Ctx) (ds : List StructItem) (env : Env) (b : Block) : Run :=
  match b with
  | .mk [] e@(.mk (.struct _ [] _ none) _) _ => Run.ofRes (literal ctx ds env 64 e)
  | _ => run budget ctx env (.mk (.block b) (blockSpan b))

def start (ctx : Ctx) (ds : List StructItem) : Run :=
  let env : Env := ⟨[],none,[]⟩
  match ctx.frame.init.body with
  | .mk [] (.mk (.any bs (.block b)) _) _ =>
    match bindersWith (domain budget ctx)
        (fun e d => domainTyWith ctx (tyOf ctx budget e.tys) d) env bs with
    | .ok envs => Run.concat (envs.map fun e => startBody ctx ds e b)
    | .fault => .done [] true
    | .gap g => .gap g
  | b => startBody ctx ds env b

def checkedStarts (ctx : Ctx) (ds : List StructItem) : Loaded :=
  match start ctx ds with
  | .gap g => .gap g
  | .done _ true => .stop .initFault
  | .done [] false => .stop .emptyStart
  | .done sts false =>
    let st := ctx.frame.state
    let ty := TypeExpr.mk (.path ⟨[st.name],st.span⟩ []) st.span
    match mapM' (valueAt ctx ds 32 ty) sts with
    | .ok _ => .ready ctx (dedup sts)
    | .gap g => .gap g
    | .fault => .stop .initFault

/-- Elaborate once with resolved declarations and checked constant bounds,
before assumptions or initialization. Rejection never retries another reader. -/
def loadPlanWith (elaborate : Ctx → Option Ctx) (p : Plan) (m : String) : Loaded :=
  match frame p m with
  | .gap g => .gap g
  | .fault => .gap (.frame "frame")
  | .ok fr =>
    match evalConsts fr [] (constOrder fr.consts) with
    | .inl l => l
    | .inr raw =>
      match bounds raw with
      | .fault => .gap (.frame "bound arithmetic")
      | .gap g => .gap g
      | .ok resolved => Id.run do
        let some ctx := elaborate resolved | return .gap (.frame "match admission")
        let f := ctx.frame
        return match ((checkBounds (boundTypes f)).orElse (fun _ => checkConstBounds f ctx (constOrder f.consts))).orElse
            (fun _ => checkAssumptions ctx f.assumptions) with
        | some l => l
        | none =>
          if largeProduct ctx 256 (.mk (.block f.init.body) f.init.span) then .gap (.frame "binder budget") else
          match declarations p ctx with
          | .gap g => .gap g
          | .fault => .gap (.frame "record bound")
          | .ok ds => checkedStarts ctx ds

/-- An initialized model always travels with all outstanding requests. -/
def read (g : Graph) (m : String) : Except String (Plan × Loaded) := do
  let p ← prepare g m
  return (p, loadPlanWith some p m)

end F0.Loading
