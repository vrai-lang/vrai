import SpecializationGeneralBoundKeys

/-! Source language for qualified selector declarations. One generic owner
per unit, arbitrarily many units and inherent methods. T ranges over the
ground selector layouts. U, when present, participates in specialization. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

structure Owner where
  path : String
  pre : String
  name : String
  methods : List Decl
  binary : Bool := false

def Owner.key (o : Owner) := o.pre ++ o.name

def Owner.params (o : Owner) :=
  if o.binary then [ident "T",ident "U"] else [ident "T"]

def Owner.item (o : Owner) : StructItem :=
  ⟨ident o.name,o.params,[⟨ident "value",ty "T",default⟩],[],default⟩

def Owner.impl (o : Owner) : ImplItem :=
  {generic with
    ty := ident o.name, typeParams := o.params,
    tyArgs := o.params.map (fun i => ty i.text), items := o.methods.map Decl.fn}

def Owner.source (o : Owner) : SrcUnit :=
  ⟨⟨[.impl o.impl,.struct o.item]⟩,o.path,o.pre,none,[]⟩

structure Catalog where
  count : Nat
  owner : Nat → Owner

def Catalog.units (c : Catalog) :=
  Array.ofFn fun i : Fin c.count => (c.owner i.val).source

def Catalog.initial (c : Catalog) : St := {units := c.units,model := default,record := true}

structure Catalog.Well (c : Catalog) : Prop where
  distinct : ∀ i, i < c.count → ∀ j, j < c.count →
    (c.owner i).key = (c.owner j).key → i = j
  reserved : ∀ i, i < c.count → ∀ j, j < c.count → ∀ x ∈ implBuiltins,
    (c.owner i).pre ++ x ≠ (c.owner j).key
  methods : ∀ i, i < c.count → ((c.owner i).methods.map Decl.method).Nodup

variable {c : Catalog}

theorem Catalog.Well.user (h : c.Well) (hi : i < c.count) :
    implBuiltins.contains (c.owner i).name = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  exact h.reserved i hi i hi _ (List.contains_iff_mem.mp e) rfl

theorem Catalog.unitAt (c : Catalog) (hi : i < c.count) :
    c.units[i]! = (c.owner i).source := by
  rw [getElem!_pos _ _ (by simpa [units] using hi)]
  simp [units]

/-- Syntax for the optional second type argument. Only T is used in
selector signatures. U can affect method identity and bound tables. -/
inductive Extra where
  | other (a : Selector.Arg)
  | interval (lo : Int) (sp : Span) (hi : Endpoint)

def lower (lo : Int) (sp : Span) : Endpoint := ⟨lo,sp,false⟩

def Extra.raw : Extra → TypeExpr
  | .other a => a.raw
  | .interval lo sp hi => .mk (.range (lower lo sp).expr hi.expr (!hi.exclusive)) default

def Extra.type : Extra → Ty
  | .other a => a.type
  | .interval lo sp hi => .range (lower lo sp).key hi.key

def Endpoint.Valid (b : Endpoint) := b.Fits ∧ b.key.toInt? = some b.number

def Extra.Valid : Extra → Prop
  | .other _ => True
  | .interval lo sp hi => (lower lo sp).Valid ∧ hi.Valid

structure Call where
  caller : Nat
  target : Nat
  arg : Selector.Arg
  extra : Option Extra := none
  span : Span := default

def Call.Valid (q : Call) (c : Catalog) :=
  q.caller < c.count ∧ q.target < c.count ∧
  q.extra.isSome = (c.owner q.target).binary ∧ ∀ x, q.extra = some x → x.Valid

def Catalog.request (c : Catalog) (q : Call) : Request :=
  ⟨q.caller,(c.owner q.target).key,q.arg.raw :: q.extra.toList.map Extra.raw,q.span⟩

def Catalog.batch (c : Catalog) : Batch Call := ⟨c.initial,c.request⟩

/-- No syntax, call site, allocated number or schedule in the identity. -/
structure Spec where
  unit : Nat
  owner : Owner
  arg : Selector.Arg
  tag : Option Ty

def Catalog.spec (c : Catalog) (q : Call) : Spec :=
  ⟨q.target,c.owner q.target,q.arg,q.extra.map Extra.type⟩

def Spec.args (r : Spec) := r.arg.type :: r.tag.toList
def Spec.id (r : Spec) := (r.owner.key,r.args)
def Spec.sub (r : Spec) := ("T",r.arg.type) :: r.tag.toList.map (fun t => ("U",t))

theorem argInj {a b : Selector.Arg} (h : a.type = b.type) : a = b := by
  cases a <;> cases b <;> simp_all [Arg.type]

theorem Catalog.Well.resolved {p q : Call} (h : c.Well) (a : p.Valid c) (b : q.Valid c)
    (eq : (c.spec p).id = (c.spec q).id) : c.spec p = c.spec q := by
  simp only [Spec.id,Spec.args,spec,Prod.mk.injEq,List.cons.injEq] at eq
  have i := h.distinct _ a.2.1 _ b.2.1 eq.1
  have tag : p.extra.map Extra.type = q.extra.map Extra.type := by
    have e := eq.2.2
    generalize p.extra.map Extra.type = x at *
    generalize q.extra.map Extra.type = y at *
    cases x <;> cases y <;> simp at e ⊢; exact e
  simp only [spec,i,argInj eq.2.1,tag]

end Independence.General
