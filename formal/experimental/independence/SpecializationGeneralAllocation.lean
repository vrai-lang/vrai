import SpecializationGeneralArguments

/-! The display name is a function of the resolved tuple. Allocation
numbers belong to one run. A miss stores the instantiated payload type. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

variable {c : Catalog} {q : Call} {s : St} {r : Spec}

def display : Ty → String
  | .nat => "Nat" | .int => "Int" | .bool => "Bool"
  | .seq .nat => "Seq<Nat>" | .seq .int => "Seq<Int>"
  | .set .nat => "Set<Nat>" | .set .int => "Set<Int>"
  | .range l h => s!"{l}..={h}"
  | _ => ""

def Spec.shown (r : Spec) := r.arg.text :: r.tag.toList.map display
def Spec.name (r : Spec) := s!"{r.owner.key}<{", ".intercalate r.shown}>"
def Spec.key (r : Spec) (f : Decl) := s!"{r.name}::{f.method}"

theorem showGround (s : St) (a : Selector.Arg) :
    (showTy a.type).run s = .ok (a.text,s) := by
  cases a <;> simp only [Arg.type,Arg.text,showTy,StateT.run_pure,pure_bind]
    <;> rfl

theorem Tables.shown (h : Tables s) (q : Call) (c : Catalog) :
    ((c.spec q).args.mapM showTy).run s = .ok ((c.spec q).shown,s) := by
  rw [Spec.args,List.mapM_cons]
  apply Chain.afterRun (showGround s _)
  simp only [Catalog.spec,Spec.shown]
  cases q.extra with
  | none => rfl
  | some x =>
    have hx : (showTy x.type).run s = .ok (display x.type,s) := by
      cases x with
      | other a =>
        have e := showGround s a
        cases a <;> exact e
      | interval lo sp hi =>
        simp only [Extra.type,showTy,StateT.run_bind,StateT.run_get,pure_bind,h.names]
        rfl
    simp only [Option.map,Option.toList,List.mapM_cons]
    exact Chain.afterRun (Chain.afterRun hx rfl) rfl

def alloc (s : St) (r : Spec) : St :=
  {s with
    types := (s.types.push ⟨r.name,.struct []⟩).modify s.types.size fun t =>
      {t with kind := .struct [⟨"value",r.arg.type⟩]}
    typeUnits := s.typeUnits.push r.unit
    monoTypes := (r.id,.def_ s.types.size) :: s.monoTypes
    monoOrigin := s.monoOrigin.insert s.types.size r.id}

theorem allocName (s : St) (r : Spec) :
    (alloc s r).types[s.types.size]!.name = r.name := by
  rw [getElem!_pos _ _ (by simp [alloc])]
  simp [alloc,Array.getElem_modify]

theorem subst_ok {α} {t : St} {a : α} {m : Check.M α} {sub : List (String × Ty)}
    (ok : m.run {s with tySubst := sub} = .ok (a,t)) :
    (withSubst sub m).run s = .ok (a,{t with tySubst := s.tySubst}) := by
  simp only [withSubst,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind]
  rw [catch_ok _ ok]
  rfl

theorem Call.Valid.arity (v : q.Valid c) :
    (c.request q).args.length = (c.owner q.target).item.typeParams.length ∧
    ((c.owner q.target).item.typeParams.map (·.text)).zip (c.spec q).args = (c.spec q).sub := by
  simp only [Catalog.request,Owner.item,Owner.params,← v.2.2.1,Catalog.spec,Spec.args,Spec.sub]
  cases q.extra <;> exact ⟨rfl,rfl⟩

theorem freshAlloc (v : q.Valid c) (ht : Tables s)
    (found : s.genericStructs.get? (c.owner q.target).key =
      some ((c.owner q.target).item,q.target))
    (miss : s.monoTypes.lookup (c.spec q).id = none) (d : Nat) :
    (instTysAt (d+2) (c.owner q.target).key (c.spec q).args q.span).run s =
      .ok (.def_ s.types.size,alloc s (c.spec q)) := by
  rw [instTysAt.eq_def]
  change s.monoTypes.lookup ((c.owner q.target).key,(c.spec q).args) = none at miss
  let r := c.spec q
  let z := {s with
    types := s.types.push ⟨r.name,.struct []⟩
    typeUnits := s.typeUnits.push r.unit
    monoTypes := (r.id,.def_ s.types.size) :: s.monoTypes
    monoOrigin := s.monoOrigin.insert s.types.size r.id}
  refine Chain.afterRun (v := s) (z := s) rfl ?_
  rw [miss]
  refine Chain.afterRun (ht.shown q c) ?_
  refine Chain.afterRun (v := s) (z := s) rfl ?_
  rw [found]
  refine Chain.afterRun (v := s.types.size) (z := z) rfl ?_
  rw [v.arity.2]
  let t := {z with cur := q.target, tySubst := r.sub}
  refine Chain.afterRun (inUnit_ok (subst_ok (a := [⟨"value",r.arg.type⟩]) (t := t) ?_)) rfl
  simp only [Owner.item,List.forIn_cons,List.any_nil,Bool.false_eq_true,↓reduceIte]
  refine Chain.afterRun (Chain.afterRun (Chain.afterRun (lookupT (s := t) (r := r) rfl d) rfl) rfl) rfl

end Independence.General
