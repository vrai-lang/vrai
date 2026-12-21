import B1Lexical

namespace B1.Lex
open Surface
open F0029.B0 (namedType)

-- Each definition starts with an empty lexical scope. Earlier functions
-- supply only signatures. All actual arguments are resolved at the call.
def helper (env : Env) (f : FnItem) : Option (Signatures × List Use) := do
  guard (f.kind == .fn && !f.isSpec && f.typeParams.isEmpty && f.selfParam.isNone &&
    allowed f.name.text && !["maps","one_of"].contains f.name.text)
  let k ← scalar f.ret
  let vars ← f.params.mapM fun | .mk x t _ => do
    guard (allowed x.text)
    return Binder.mk x.text x.span (← scalar t)
  guard (distinct (vars.map Binder.name))
  let v ← block (resolve 127) {env with vars, receiver := false} false f.body
  guard (v.kind == k)
  return ((⟨f.name.text,f.name.span,k⟩,vars.map Binder.kind) :: env.helpers,v.uses)

def method (h : Header) (env : Env) (f : FnItem) : Option (List Use) := do
  guard (!f.isSpec && f.typeParams.isEmpty && f.params.isEmpty && allowed f.name.text)
  let (act,init) := (f.name.text == h.next || f.name.text == h.init, f.name.text == h.init)
  guard (if act then f.kind == .action && namedType h.state.name.text f.ret
    else f.kind == .fn && namedType "Bool" f.ret)
  guard (if init then f.selfParam.isNone else f.selfParam.map (·.mode) == some .move)
  if init then
    let .mk [] tail _ := f.body | none
    return (← writes (resolve 127) env true tail).uses
  let v ← block (resolve 127) {env with receiver := true} act f.body
  guard (v.kind == (if act then Kind.record else Kind.flag))
  return v.uses

def resolveAll (h : Header) : Option (List Use) := do
  let fields ← h.state.fields.mapM fun f => do
    return Binder.mk f.name.text f.name.span (← column f.ty)
  let functions := h.items.filterMap fun | .fn f => some f.name.text | _ => none
  let names := h.methods.map (·.name.text)
  guard (distinct (fields.map Binder.name) && distinct names &&
    distinct (h.state.name.text :: h.selected.name.text :: functions) &&
    names.contains h.init && names.contains h.next)
  guard (h.inv.invariants.all fun o =>
    match o.key with
    | [_,m] => m != h.init && m != h.next && names.contains m
    | _ => false)
  let mut env : Env := ⟨h.state.name.text,fields,[],[],false⟩
  let mut uses := []
  for item in h.items do
    match item with
    | .fn f =>
      let (helpers,refs) ← helper env f
      uses := uses ++ refs
      env := {env with helpers}
    | .impl _ =>
      for f in h.methods do
        uses := uses ++ (← method h env f)
    | _ => pure ()
  return uses

end B1.Lex

namespace B1
open Surface

structure Reading where
  layout : Layout
  uses : List Lex.Use
  deriving DecidableEq

-- A bounded independent scope pass for this block. This does not certify
-- a program or replace ordinary type checking.
def scope (g : Graph) (call : Scope.Invocation) : Option Reading := do
  guard (!g.entry.isEmpty && g.models == [call.model])
  let h ← header g call
  let uses ← Lex.resolveAll h
  let layout ← h.layout call
  guard (ordered layout)
  return ⟨layout,uses⟩

theorem scope_source (g : Graph) (c : Scope.Invocation) (xs : List (String × Option String)) :
    scope {g with lowered := xs} c = scope g c := rfl

theorem scope_header {g c r} (ok : scope g c = some r) :
    ∃ h, header g c = some h ∧ Lex.resolveAll h = some r.uses ∧
      h.layout c = some r.layout ∧ ordered r.layout = true := by
  unfold scope at ok
  simp only [guard,bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨_,_,h,hh,refs,er,l,el,_,ord,eq⟩ := ok
  cases eq
  exact ⟨h,hh,er,el,by split at ord <;> simp_all⟩

end B1
