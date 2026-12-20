import B0Expressions

/-! Experimental Boolean records. Selection, names, signatures, assignments,
    recording keys and request identity are all read from Surface syntax alone. -/
namespace F0029.B0
open Surface Rules

def identifier (name : String) : Bool :=
  match name.toList with
  | [] => false
  | c :: cs =>
    (c.isAlpha || (c == '_' && !cs.isEmpty)) &&
    cs.all (fun x => x.isAlphanum || x == '_') &&
    !["action","all","any","as","choose","const","else","exists","false","fn",
      "for","if","impl","in","let","match","model","require","self","spec",
      "struct","trait","true","type","use"].contains name

def distinctNames (xs : List Ident) (seen : List String := []) : Rules Unit :=
  match xs with
  | [] => pure ()
  | x :: rest => do
    ensure (identifier x.text) ⟨.name x.text, some x.span⟩
    ensure (!seen.contains x.text) ⟨.duplicate x.text, some x.span⟩
    distinctNames rest (x.text :: seen)

def namedType (name : String) : TypeExpr → Bool
  | .mk (.path ⟨[x],_⟩ []) _ => x.text == name
  | _ => false

def reference (owner : String) : Expr → Rules Reference
  | .mk (.path ⟨[t,m],p⟩) s => do
    ensure (t.text == owner) ⟨.reference, some t.span⟩
    return ⟨t,m,p,s⟩
  | e => .stop ⟨.reference, some (spanOf e)⟩

structure Settings where
  initial : Reference
  step : Reference
  requests : List Reference

def settings (owner : String) (model : ModelItem) : Rules Settings := do
  let [.set i a _, .set n b _, .set q xs _, .set d flag _] := model.entries
    | .stop ⟨.settings, some model.span⟩
  ensure (i.text == "init") ⟨.settings, some i.span⟩
  ensure (n.text == "next") ⟨.settings, some n.span⟩
  ensure (q.text == "invariants") ⟨.settings, some q.span⟩
  ensure (d.text == "deadlock") ⟨.settings, some d.span⟩
  let init ← reference owner a
  let step ← reference owner b
  ensure (init.member.text != step.member.text) ⟨.reference, some step.path⟩
  let .mk (.seq rs) s := xs | .stop ⟨.requests, some (spanOf xs)⟩
  ensure (!rs.isEmpty) ⟨.requests, some s⟩
  let refs ← rs.mapM (reference owner)
  let .mk (.bool false) _ := flag | .stop ⟨.deadlock, some (spanOf flag)⟩
  return ⟨init,step,refs⟩

def declarations (g : Graph) (selected : String) : Rules (Source × List Reference) := do
  let [file] := g.files | .stop ⟨.entry,none⟩
  ensure (!g.entry.isEmpty && file.path == g.entry) ⟨.entry,none⟩
  let items := file.ast.items
  ensure (items.length == 3) ⟨.declarations,none⟩
  let [st] := items.filterMap fun | .struct s => some s | _ => none
    | .stop ⟨.record,none⟩
  let [impl] := items.filterMap fun | .impl i => some i | _ => none
    | .stop ⟨.implementation,none⟩
  let [m] := items.filterMap fun | .model m => some m | _ => none
    | .stop ⟨.selection,none⟩
  ensure (g.models == [selected] && m.name.text == selected) ⟨.selection,some m.name.span⟩
  ensure m.base.isNone ⟨.inlineModel,some m.span⟩
  distinctNames [st.name,m.name]
  ensure (!["Self","Bool","Int","Nat","Map","Set","Seq","Option"].contains st.name.text)
    ⟨.name st.name.text,some st.name.span⟩
  ensure (st.typeParams.isEmpty && st.derived.isEmpty && !st.fields.isEmpty)
    ⟨.record,some st.span⟩
  distinctNames (st.fields.map FieldDecl.name)
  let _ ← st.fields.mapM fun f => ensure (namedType "Bool" f.ty) ⟨.fieldType,some f.span⟩
  ensure (impl.ty.text == st.name.text && impl.typeParams.isEmpty && impl.bounds.isEmpty &&
    impl.traitPath.isNone && impl.traitArgs.isEmpty && impl.tyArgs.isEmpty)
    ⟨.implementation,some impl.span⟩
  distinctNames (impl.items.map FnItem.name)
  let h ← settings st.name.text m
  return (⟨file,st,impl,m,h.initial,h.step⟩, h.requests)

def body (fn : FnItem) (kind : FnKind) (receiver : Bool) (result : String) : Rules Expr := do
  let matchesReceiver := if receiver then fn.selfParam.map (·.mode) == some .move
                         else fn.selfParam.isNone
  ensure (fn.kind == kind && matchesReceiver && !fn.isSpec && fn.params.isEmpty &&
    fn.typeParams.isEmpty && namedType result fn.ret) ⟨.signature,some fn.span⟩
  let .mk [] tail _ := fn.body | .stop ⟨.body,some fn.span⟩
  return tail

/-- Tabulate in declaration order. Every Fin has a value without a
    fallback index or default expression, even when assignments are reversed. -/
def tabulate (f : Ident → Rules α) : (xs : List Ident) → Rules (Fin xs.length → α)
  | [] => .done Fin.elim0
  | x :: xs => do
    let first ← f x
    let rest ← tabulate f xs
    return Fin.cases first rest

theorem tabulate_get {f : Ident → Rules α} {fs : List Ident} {values}
    (h : (tabulate f fs).Yields values) (i : Fin fs.length) :
    (f (fs.get i)).Yields (values i) := by
  induction fs with
  | nil => exact Fin.elim0 i
  | cons head tail ih =>
    rw [tabulate] at h
    obtain ⟨v,hv,h⟩ := bind_iff.mp h
    obtain ⟨vs,hvs,h⟩ := bind_iff.mp h
    change Yields (.done (Fin.cases v vs)) values at h
    cases h
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hv
    · exact ih hvs j

def assignments (fs : List Ident) (owner : String) (value : Expr → Rules α) (e : Expr) :
    Rules (Fin fs.length → α) := do
  let .mk (.struct ⟨[id],_⟩ [] given none) s := e | .stop ⟨.assignment,some (spanOf e)⟩
  ensure (id.text == owner || id.text == "Self") ⟨.record,some id.span⟩
  distinctNames (given.map Prod.fst)
  let _ ← given.mapM fun (k,_) =>
    ensure ((fs.map Ident.text).contains k.text) ⟨.unknownField k.text,some k.span⟩
  tabulate (fun field => do
    let (key,rhs) ← demand (given.find? fun x => x.1.text == field.text)
      ⟨.missingField field.text,some s⟩
    value (← demand rhs ⟨.assignment,some key.span⟩)) fs

def action (s : Source) (r : Reference) (receiver : Bool) : Rules Expr := do
  let f ← demand (s.methods.items.find? (·.name.text == r.member.text))
    ⟨.missingMethod r.member.text,some r.path⟩
  body f .action receiver s.record.name.text

def predicate (fs : List Ident) (f : FnItem) : Rules (Predicate fs.length) := do
  ensure (f.name.text != "Some" && f.name.text != "None") ⟨.name f.name.text,some f.name.span⟩
  let e ← body f .fn true "Bool"
  return ⟨⟨f.name,f.span⟩,(← expression fs .boolean e).val⟩

def request (ps : List (Predicate n)) (r : Reference) : Rules (Request ps.length) := do
  let i ← demand ((List.finRange ps.length).find? fun i =>
    (ps.get i).decl.name.text == r.member.text) ⟨.missingMethod r.member.text,some r.path⟩
  return ⟨r,i⟩

def program (s : Source) (refs : List Reference) : Rules Program := do
  let fs := s.record.fields.map FieldDecl.name
  let owner := s.record.name.text
  let init ← assignments fs owner initialValue (← action s s.initial false)
  let step ← assignments fs owner (fun e => do return (← expression fs .boolean e).val)
    (← action s s.step true)
  let others := s.methods.items.filter fun f =>
    f.name.text != s.initial.member.text && f.name.text != s.step.member.text
  let ps ← others.mapM (predicate fs)
  let rs ← refs.mapM (request ps)
  return ⟨fs,init,step,ps,rs⟩

end F0029.B0
