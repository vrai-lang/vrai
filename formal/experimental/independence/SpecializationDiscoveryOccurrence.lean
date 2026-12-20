import SpecializationDiscoveryDeclarations

/-! Resolve the path and written arguments in the calling unit, before
deduplication. Occurrences retain the actual syntax and member ordinal even
when two calls share an allocation. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

structure Site where
  caller : Nat
  path : Path
  member : Ident
  written : List TypeExpr
  actuals : List Surface.Arg
  callee : Span
  span : Span

def Site.expr (p : Site) : Expr :=
  .mk (.call (.mk (.genericPath p.path p.written (some p.member)) p.callee) p.actuals) p.span

def Site.resolve (p : Site) : Check.M (String × List Ty) := do
  let key ← qualify p.path
  let ts ← p.written.mapM Check.ty
  return (key,ts)

def literalRange : TypeExpr → Bool
  | .mk (.range (.mk (.int _) _) (.mk (.int _) _) _) _ => true
  | _ => false

def admissible : List TypeExpr → Bool
  | [a] => groundSyntax a
  | [a,b] => groundSyntax a && (groundSyntax b || literalRange b)
  | _ => false

def second : TypeExpr → Ty → Option Extra
  | .mk (.range (.mk (.int l) sp) (.mk (.int h) ep) incl) _, .range .. =>
      some (.interval l sp ⟨h,ep,!incl⟩)
  | _, t => (ground t).map Extra.other

def arguments (ts : List TypeExpr) (tys : List Ty) : Option (Selector.Arg × Option Extra) := do
  match ts,tys with
  | [_],[a] => return (← ground a,none)
  | [_,t],[a,b] => return (← ground a,some (← second t b))
  | _,_ => none

structure Occurrence where
  site : Site
  call : Call
  member : Nat

def Occurrence.spec (o : Occurrence) (ds : List Definition) := (catalog ds).spec o.call

/-- The batch's caller is a slot in the *projected* catalog. Ground types
and literal ranges have no caller-local names. The actual caller remains
in Site and is used by the production reader and recorder. -/
def select (ds : List Definition) (p : Site) (id : String × List Ty) :
    Option Occurrence := do
  let i ← ds.findIdx? (·.owner.key == id.1)
  let d ← ds[i]?
  let j ← d.owner.methods.findIdx? (·.method == p.member.text)
  let f ← d.owner.methods[j]?
  let (arg,extra) ← arguments p.written id.2
  let q : Call := ⟨i,i,arg,extra,p.callee⟩
  guard (f.method == p.member.text && f.params.length == p.actuals.length &&
    ((catalog ds).spec q).id == id && Infer.call (catalog ds) q)
  return ⟨p,q,j⟩

def occurrence (s : St) (ds : List Definition) (p : Site) : Option Occurrence := do
  guard (admissible p.written && p.actuals.all fun | .mk n _ => n.isNone)
  let (id,_) ← (p.resolve.run {s with cur := p.caller}).toOption
  guard (!s.genericTypes.contains id.1 && s.genericStructs.contains id.1)
  select ds p id

structure Selected (ds : List Definition) (p : Site) (id : String × List Ty)
    (o : Occurrence) : Prop where
  site : o.site = p
  span : o.call.span = p.callee
  identity : (o.spec ds).id = id
  valid : o.call.Valid (catalog ds)
  member : ∃ d f, ds[o.call.target]? = some d ∧
    d.owner.methods[o.member]? = some f ∧ f.method = p.member.text ∧
    f.params.length = p.actuals.length

theorem select_origin {ds p id o} (ok : select ds p id = some o) : Selected ds p id o := by
  obtain ⟨i,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨d,owner,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨f,member,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨a,b⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,test,e⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj e
  simp only [guard,failure,pure] at test
  split at test <;> try contradiction
  rename_i valid
  simp only [Bool.and_eq_true,beq_iff_eq] at valid
  exact ⟨rfl,rfl,valid.1.2,(Infer.call_sound valid.2).1,
    d,f,owner,member,valid.1.1.1,valid.1.1.2⟩

theorem occurrence_origin {s ds p o} (ok : occurrence s ds p = some o) :
    ∃ t, p.resolve.run {s with cur := p.caller} = .ok ((o.spec ds).id,t) ∧
      Selected ds p (o.spec ds).id o ∧
      s.genericTypes.contains (o.spec ds).id.1 = false ∧
      s.genericStructs.contains (o.spec ds).id.1 = true := by
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨id,t⟩,run,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,test,h⟩ := Option.bind_eq_some_iff.mp h
  have sel := select_origin h
  rw [sel.identity]
  simp only [guard,failure,pure] at test
  split at test <;> try contradiction
  rename_i good
  simp only [Bool.and_eq_true,Bool.not_eq_true'] at good
  refine ⟨t,?_,sel,good⟩
  cases e : p.resolve.run {s with cur := p.caller} <;> simp [e,Except.toOption] at run
  rw [run]

theorem selected_method {ds p id o} (h : Selected ds p id o) :
    ∃ f, (o.spec ds).owner.methods[o.member]? = some f ∧ f.method = p.member.text ∧
      f.params.length = p.actuals.length := by
  obtain ⟨d,f,owner,member,rest⟩ := h.member
  exact ⟨f,by simp only [Occurrence.spec,Catalog.spec,owner_at owner,member],rest⟩

end Independence.Discovery
