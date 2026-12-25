import SpecializationDiscoverySource

/-! Read declaration identity through the real registry. A declaration has
both a resolved unit and a parser location. They are different indices even
for a simple reordered list of imports. -/
namespace Independence.Discovery
open Surface Check General Selector
open F0029.Raw.Provider (bareName Location)

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

def declare : Check.M Unit := do
  declareTypes
  declareConsts false
  checkGivens
  defineTypes
  declareCallables
  declareDerived
  declareSpecs

def remainder : Check.M ModelInfo := do
  let errors := (← defineConsts) ++ (← defineCallables)
  if let some d ← firstError errors then throw d
  let info ← inUnit 0 (lowerModel false)
  if let some d ← firstError (← drainPending) then throw d
  markRecursion
  return info

theorem split_run : Check.run false = (declare >>= fun _ => remainder) := by
  simp only [Check.run,declare,remainder,bind_assoc]
  rfl

/-- Only shapes already covered by the independence theorem. No alias or
user-defined type is reinterpreted by spelling. -/
def ground : Ty → Option Selector.Arg
  | .bool => some .bool
  | .nat => some .nat
  | .int => some .int
  | .seq .nat => some .seqNat
  | .seq .int => some .seqInt
  | .set .nat => some .setNat
  | .set .int => some .setInt
  | _ => none

theorem resolved_ground {t : Ty} {a : Selector.Arg} (h : ground t = some a) :
    a.type = t := by
  unfold ground at h
  split at h <;> cases h <;> rfl

def groundSyntax : TypeExpr → Bool
  | .mk (.path ⟨[x],_⟩ []) _ => ["Bool","Nat","Int"].contains x.text
  | .mk (.path ⟨[x],_⟩ [a]) _ =>
    ["Seq","Set"].contains x.text && [some "Nat",some "Int"].contains (bareName a)
  | _ => false

def parameter (s : St) (binder : String) : Param → Option (String × Annotation)
  | .mk x t _ => do
    if bareName t == some binder then return (x.text,.var)
    guard (groundSyntax t)
    let (resolved,_) ← (Check.ty t s).toOption
    return (x.text,.fixed (← ground resolved))

def method (s : St) (binder : String) (f : FnItem) : Option Decl := do
  guard (!f.isSpec && f.kind == .fn && f.selfParam.isNone && f.typeParams.isEmpty &&
    bareName f.ret == some binder)
  let .mk [] tail _ := f.body | none
  return ⟨← f.params.mapM (parameter s binder),tail,f.name.text⟩

structure Definition where
  unit : Nat
  location : Location
  owner : Owner

def definition (g : Graph) (s : St) (u : Nat) (t : StructItem) : Option Definition := do
  let un ← s.units[u]?
  let key := un.pre ++ t.name.text
  let (_,v) ← s.genericStructs.get? key
  guard (v == u)
  let [(w,_)] ← s.genericImpls.get? key | none
  guard (w == u)
  let file ← g.files.findIdx? (·.path == un.path)
  let index ← un.file.items.findIdx? fun
    | .impl d => d.ty.text == t.name.text
    | _ => false
  let loc : Location := ⟨file,un.path,index⟩
  let .impl d ← loc.read g | none
  let a :: bs := t.typeParams | none
  let b :: cs := d.typeParams | none
  let [field] := t.fields | none
  guard (t.derived.isEmpty && bareName field.ty == some a.text &&
    d.ty.text == t.name.text && d.traitPath.isNone && d.traitArgs.isEmpty &&
    d.bounds.isEmpty && bs.length == cs.length && cs.length ≤ 1 &&
    d.tyArgs.map bareName == d.typeParams.map (some ·.text) &&
    (t.typeParams ++ d.typeParams).all (fun x => !implBuiltins.contains x.text) &&
    (d.typeParams.map (·.text)).eraseDups.length == d.typeParams.length &&
    !d.items.isEmpty)
  let methods ← d.items.mapM (method {s with cur := u} b.text)
  return ⟨u,loc,⟨un.path,un.pre,t.name.text,methods,!cs.isEmpty⟩⟩

def definitions (g : Graph) (s : St) : Option (List Definition) := do
  guard (decide (g.files.map (·.path)).Nodup)
  let groups ← (List.range s.units.size).mapM fun u => do
    let un ← s.units[u]?
    let heads := un.file.items.filterMap fun
      | .struct t => if t.typeParams.isEmpty then none else some t
      | _ => none
    heads.mapM (definition g s u)
  return groups.flatten

def catalog (ds : List Definition) : Catalog :=
  ⟨ds.length,fun i => (ds[i]?.map Definition.owner).getD ⟨"","","",[],false⟩⟩

theorem owner_at {ds : List Definition} {d i} (h : ds[i]? = some d) :
    (catalog ds).owner i = d.owner := by simp [catalog,h]

theorem method_origin {s x f decl} (h : method s x f = some decl) :
    f.name.text = decl.method ∧ bareName f.ret = some x ∧
    (∃ span, f.body = .mk [] decl.tail span) ∧
    f.params.mapM (parameter s x) = some decl.params := by
  obtain ⟨_,test,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard,failure,pure] at test
  split at test <;> try contradiction
  rename_i good
  split at h <;> try contradiction
  rename_i tail sp body
  obtain ⟨ps,params,e⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj e
  exact ⟨rfl,beq_iff_eq.mp (Bool.and_eq_true_iff.mp good).2,⟨sp,body⟩,params⟩

theorem definition_origin {g s u t d} (ok : definition g s u t = some d) :
    d.unit = u ∧ ∃ un impl binder rest,
      s.units[u]? = some un ∧ d.owner.key = un.pre ++ t.name.text ∧
      d.location.read g = some (.impl impl) ∧ impl.ty.text = d.owner.name ∧
      impl.typeParams = binder :: rest ∧
      impl.items.mapM (method {s with cur := u} binder.text) = some d.owner.methods := by
  obtain ⟨un,unit,h⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l,_,h⟩ := Option.bind_eq_some_iff.mp h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨file,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨i,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨item,hit,h⟩ := Option.bind_eq_some_iff.mp h
  cases item <;> try contradiction
  rename_i impl
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i binder rest binds
  split at h <;> try contradiction
  obtain ⟨_,test,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ms,methods,e⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj e
  simp only [guard,failure,pure] at test
  split at test <;> try contradiction
  rename_i good
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  exact ⟨rfl,un,impl,binder,rest,unit,rfl,hit,by change impl.ty.text = t.name.text; grind,binds,methods⟩

end Independence.Discovery
