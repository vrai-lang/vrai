import Frontend

namespace Frontend
open Surface SourceSem

def excluded : ModelEntry → Bool
  | .set k _ _ => k.text ∈ ["expect","inductive","properties","step_properties","fairness","symmetry"]
  | _ => false

def partition (es : List ModelEntry) : Metadata :=
  ⟨es.zipIdx.filter (!excluded ·.1), es.zipIdx.filter (excluded ·.1)⟩

def replaceEntries (g : Graph) (m : String) (es : List ModelEntry) : Graph :=
  { g with files := g.files.map fun f =>
    { f with ast := { items := f.ast.items.map fun
      | .model x => .model (if x.name.text == m then { x with entries := es } else x)
      | x => x } } }

def view (g : Graph) (m : String) (es : List ModelEntry) : SafetyProjection :=
  let md := partition es
  ⟨if md.excluded.isEmpty then g else replaceEntries g m (es.filter (!excluded ·)), md⟩

private def validRef (items : List Item) (owner kind : String) (e : Expr) (domain : Option String := none) : Bool := Id.run do
  let some (o,n) := pair e | return false
  if o.text != owner then return false
  let [Item.struct st] := items.filter (fun
    | .struct s => s.name.text == owner
    | .type t => t.name.text == owner
    | _ => false) | return false
  if !st.typeParams.isEmpty then return false
  let [(i,f)] := items.flatMap (fun
    | .impl i => if i.ty.text == owner && i.traitPath.isNone then
        (i.items.filter (·.name.text == n.text)).map (i,·) else []
    | _ => []) | return false
  if !i.typeParams.isEmpty || !i.tyArgs.isEmpty || f.isSpec || !f.typeParams.isEmpty then return false
  let self := f.selfParam.any (·.mode == .move)
  let ret := typeName? f.ret
  match kind with
  | "properties" | "fairness" =>
    return f.kind == .fn && f.selfParam.isNone && f.params.isEmpty &&
      ret == some (if kind == "properties" then "Temporal" else "Fairness")
  | "step_properties" =>
    let [.mk _ t _] := f.params | return false
    return f.kind == .fn && self && typeName? t == some owner && ret == some "Bool"
  | "action" =>
    if f.kind != .action || !self || ret != some owner then return false
    match domain, f.params with
    | none, [] => return true
    | some n, [.mk _ t _] => return typeName? t == some n
    | _, _ => return false
  | "inductive" | "invariants" =>
    return f.kind == .fn && self && f.params.isEmpty && ret == some "Bool"
  | _ => return false

private def atomDomain (items : List Item) (es : List ModelEntry) (n : String) : Bool := Id.run do
  let [.atoms _ xs _] := es.filter (fun
    | .atoms t _ _ => t.text == n | _ => false) | return false
  let [.type t] := items.filter (fun | .type t => t.name.text == n | _ => false) | return false
  let .atoms := t.def_ | return false
  return t.typeParams.isEmpty && !xs.isEmpty && (xs.map (·.text)).eraseDups.length == xs.length

-- Validate one direct action or one universally bound atom passed to a typed action.
-- No fairness hypothesis enters the transition relation.
private def fair (items : List Item) (es : List ModelEntry) (owner : String)
    (x : Expr) : Option (String × String) := do
  let (arg,body) ← match x with
    | .mk (.quant .all [.mk (.mk (.path ⟨[v],_⟩) _) (.type ty) _] (.mk [] b _)) _ => do
      let n ← typeName? ty
      guard (atomDomain items es n)
      pure (some (v.text,n),b)
    | _ => pure (none,x)
  let .mk (.call c [.mk none a]) _ := body | none
  let k ← bare c
  guard (k.text ∈ ["weakly_fair","strongly_fair"])
  match arg with
  | none =>
    guard (validRef items owner "action" a none)
    return (k.text,(← pair a).2.text)
  | some (v,n) =>
    let .mk (.closure [.mk s ty _] (.mk (.block (.mk []
      (.mk (.method r f [.mk none y]) _) _)) _)) _ := a | none
    guard (typeName? ty == some owner && s.text != v &&
      (← bare r).text == s.text && (← bare y).text == v)
    let method := Expr.mk (.path ⟨[⟨owner,f.span⟩,f],f.span⟩) f.span
    guard (validRef items owner "action" method (some n))
    return (k.text,f.text)

private def valid (items : List Item) (es : List ModelEntry) (owner key : String)
    (e : Expr) : Bool := Id.run do
  let ref := fun k x => validRef items owner k x none
  match key with
  | "expect" =>
    let .mk (.call c [.mk none x]) _ := e | return false
    let some tag := bare c | return false
    let k := match tag.text with
      | "invariant" => "invariants"
      | "property" => "properties"
      | "step_property" => "step_properties"
      | _ => ""
    let some (.mk (.seq xs) _,_) := setting es k | return false
    let some (_,n) := pair x | return false
    return ref k x && xs.any fun y => ref k y && (pair y).any (·.2.text == n.text)
  | "inductive" | "properties" | "step_properties" =>
    let .mk (.seq xs) _ := e | return false
    let ns := xs.filterMap fun x => Id.run do
      if key == "properties" then
        if let .mk (.call c [.mk none a]) _ := x then
          if (bare c).any (·.text == "eventually") && ref "invariants" a then
            return (pair a).map fun p => (true,p.2.text)
      if ref key x then return (pair x).map fun p => (false,p.2.text)
      return none
    return !xs.isEmpty && ns.eraseDups.length == xs.length
  | "symmetry" =>
    let .mk (.seq xs) _ := e | return false
    let ns := xs.filterMap fun x => (bare x).map (·.text)
    return !xs.isEmpty && ns.eraseDups.length == xs.length && ns.all (atomDomain items es)
  | "fairness" =>
    let .mk (.seq xs) _ := e | return ref key e
    let names := xs.filterMap (fair items es owner)
    return !xs.isEmpty && names.eraseDups.length == xs.length
  | _ => return false

private def checkEntries (items : List Item) (es : List ModelEntry) : Except String Unit := do
  let names := es.filterMap fun | .set k _ _ => some k.text | _ => none
  if names.eraseDups.length != names.length then throw "duplicate setting"
  for entry in es do
    if excluded entry then
      let .set k e _ := entry | throw "metadata"
      let some (ini,_) := setting es "init" | throw "metadata owner"
      let some (o,_) := pair ini | throw "metadata owner"
      unless valid items es o.text k.text e do throw ("invalid or unsupported: " ++ k.text)
    else
      match entry with
      | .atoms .. | .const .. => pure ()
      | .set k _ _ => unless keys.contains k.text do throw ("unknown: " ++ k.text)
      | _ => throw "unresolved model entry"

def restricted : ModelEntry → Bool
  | .set k _ _ => k.text ∈ ["constraints","step_constraints","terminal"]
  | _ => false

def validate (items : List Item) (es : List ModelEntry) : Except String Unit :=
  match es.find? restricted with
  | none => checkEntries items es
  | some (.set k _ _) => .error ("restricted: " ++ k.text)
  | some _ => .error "restricted entry"

def project (g : Graph) (m : String) : Except String SafetyProjection :=
  match entryItems g with
  | .ok (_,items) =>
    match selectModel m items with
    | .ok x => match validate items x.entries with
      | .ok _ => .ok (view g m x.entries)
      | .error e => .error e
    | .gap (.frame s) => .error s
    | _ => .error "model selection"
  | _ => .error "one entry unit, no imports"

def pipeline (modules models : Stage) (g : Graph) (m : String) : Except String SafetyProjection := do
  project (← compose modules models g m) m

end Frontend
