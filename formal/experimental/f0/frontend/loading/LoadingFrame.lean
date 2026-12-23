import LoadingPlan

namespace F0.Loading
open SourceSem Surface

def structs (items : List Item) : List StructItem :=
  items.filterMap fun | .struct s => some s | _ => none

def namedPayloads (items : List Item) : List StructItem :=
  items.flatMap fun
    | .type ⟨_, [], .variant cs, _⟩ => cs.filterMap fun
      | ⟨id,.named ds,s⟩ => some ⟨id,[],ds,[],s⟩
      | _ => none
    | _ => []

/-- Canonicalize linked type names before narrowing constants or fields.
Cycles and over-deep types are gaps, never a guess by suffix. -/
def expandType (keepRanges : Bool) (aliases : List (String × TypeExpr)) : Nat → TypeExpr → Res TypeExpr
  | 0, _ => .gap .fuel
  | n+1, t@(.mk (.path ⟨[x],_⟩ []) _) => do
    match aliases.filter (·.1 == x.text) with
    | [] => pure t
    | [(_,dest@(.mk (.range ..) _))] => if keepRanges then pure t else pure dest
    | [(_,dest)] => expandType keepRanges aliases n dest
    | _ => .gap (.frame "ambiguous alias")
  | n+1, .mk (.path p args) s => do pure (.mk (.path p (← mapM' (expandType keepRanges aliases n) args)) s)
  | _, t => .ok t

abbrev expand := expandType false

def recordAt (ds : List StructItem) (owner : String) (p : Path) : Option StructItem := do
  let [x] := p.segments | none
  let name := if x.text == "Self" then owner else x.text
  let [st] := ds.filter (·.name.text == name) | none
  guard (st.typeParams.isEmpty && (st.fields.map (·.name.text)).Nodup)
  return st

def records (aliases : List (String × TypeExpr)) (ds : List StructItem) (owner : String) : Nat → Expr → Res Unit
  | 0, _ => .gap .fuel
  | n+1, .mk k s => do
    if let .struct p args fs base := k then
      let some st := recordAt ds owner p | .gap (.construct "record declaration" s)
      unless args.isEmpty do .gap (.construct "generic record" s)
      if let some why := recordIssue st p fs base then .gap (.construct why s)
      for (x,v) in fs do
        let some d := st.fields.find? (·.name.text == x.text) | .gap (.name x.text)
        let ty ← expand aliases 64 d.ty
        let bad := Res.gap (α := Unit) (.construct "field type" x.span)
        match v with
        | some (.mk (.bool _) _) => unless typeName? ty == some "Bool" do bad
        | some (.mk (.int z) _) =>
          unless inRange z do bad
          match ty with
          | .mk (.range ..) _ => pure ()
          | _ => unless [some "Int",some "Nat"].contains (typeName? ty) do bad
        | _ => pure ()
    let _ ← mapM' (records aliases ds owner n) (children k)
    pure ()

/-- Parallel to SemFrame.readFrame. Keep original bodies, resolve Self at
each impl, and accept refinement entries only with their pending requests. -/
def frame (plan : Plan) (m : String) : Res Frame := do
  let (unit, items) ← entryItems plan.view.graph
  itemsRead items
  let model ← selectModel m items
  let es := model.entries
  let refs := es.flatMap fun | .refines rs _ => rs | _ => []
  unless refs.length == plan.pending.length do .gap (.frame "refinements")
  entriesRead (es.filter fun | .refines .. => false | _ => true)
  let positioned := indexed 0 es
  let domains := es.filterMap fun
    | .atoms t xs _ => some (t.text, xs.map (·.text)) | _ => none
  let variants := items.filterMap fun
    | .type ⟨n, [], .variant cs, _⟩ => some (n.text, cs.map (·.name.text)) | _ => none
  let ctors := items.filterMap fun
    | .type ⟨n, [], .variant cs, _⟩ => some (n.text, cs) | _ => none
  let aliases := items.filterMap fun
    | .type ⟨n, [], .alias t, _⟩ => some (n.text, t) | _ => none
  let bindings := positioned.filterMap fun
    | (i, .const n v _) => some (n.text, i, v) | _ => none
  let consts ← mapM' (fun (c : ConstItem) =>
      match c.value, bindings.find? (·.1 = c.name.text), isNat c.ty with
      | _, _, true => .gap (.construct "Nat constant" c.span)
      | none, some (_, i, v), false => .ok (c.name.text, i, v)
      | some _, _, false => .gap (.construct "constant value on the declaration" c.span)
      | none, none, false => .gap (.name c.name.text))
    (items.filterMap fun | .const c => some c | _ => none)
  let (initE, _) ← opt "init" (setting es "init")
  let (nextE, _) ← opt "next" (setting es "next")
  let (io, im) ← opt "init path" (pair initE)
  let (no, nm) ← opt "next path" (pair nextE)
  if io.text ≠ no.text then .gap (.frame "init and next owners") else
  let state ← opt "state struct" (items.findSome? fun
    | .struct s => if s.name.text = io.text ∧ s.typeParams = [] then some s else none
    | _ => none)
  let methods := items.foldr (fun it acc => match it with
    | .impl i => if i.ty.text = io.text ∧ i.traitPath.isNone ∧ i.typeParams = [] then i.items ++ acc else acc
    | _ => acc) []
  let functions := items.filterMap fun | .fn f => some f | _ => none
  let ds := structs items ++ namedPayloads items
  let names := items.filterMap fun
    | .type t => some t.name.text
    | .struct st => some st.name.text
    | _ => none
  unless names.Nodup do .gap (.frame "duplicate type declaration")
  let bodies := items.flatMap fun
    | .impl i => i.items.map fun f => (i.ty.text, Expr.mk (.block f.body) f.span)
    | .fn f => [("", Expr.mk (.block f.body) f.span)]
    | _ => []
  let _ ← mapM' (fun (o,e) => records aliases ds o 256 e) (bodies ++ bindings.map ("", ·.2.2))
  match (methods ++ functions).find? (fun f => isNat f.ret ∨ f.params.any fun | .mk _ t _ => isNat t) with
  | some f => .gap (.construct "Nat parameter or result" f.span)
  | none => pure ()
  let method := fun (n : String) => opt ("method " ++ n) (methods.find? (·.name.text = n))
  let init ← method im.text
  let next ← method nm.text
  let assumptions ← match settingAt es "assumptions" with
    | none => pure []
    | some (j, v, _) => do
      let xs ← readList v
      mapM' (fun (i, e) => do
          let f ← opt "assumption name" (bare e)
          let fn ← opt ("function " ++ f.text) (functions.find? (·.name.text = f.text))
          pure (⟨.assumptions, j, i, e⟩, fn))
        (indexed 0 xs)
  let requests ← match settingAt es "invariants" with
    | none => pure []
    | some (j, v, _) => do
      let xs ← readList v
      mapM' (fun (i, e) => do
          let (o, mem) ← opt "invariant path" (pair e)
          if o.text ≠ io.text then .gap (.frame "invariant owner") else
          let fn ← method mem.text
          pure (⟨.invariants, j, i, e⟩, fn))
        (indexed 0 xs)
  let deadlock ← match settingAt es "deadlock" with
    | none => pure .absent
    | some (j, .mk (.bool b) vs, _) => pure (.explicit j b vs)
    | some (_, e, _) => .gap (.construct "deadlock" (exprSpan e))
  let constTys := items.filterMap fun | .const c => some (c.name.text, c.ty) | _ => none
  let constTys ← mapM' (fun (k,t) => do pure (k, ← expandType true aliases 64 t)) constTys
  let state := { state with fields := ← mapM' (fun (d : FieldDecl) => do
    pure { d with ty := ← expandType true aliases 64 d.ty }) state.fields }
  pure { unit, domains, variants, ctors, aliases, consts, constTys, state, methods, functions, init, next,
         assumptions, requests, deadlock }

end F0.Loading
