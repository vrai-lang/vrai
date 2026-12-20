import InstanceDeclared

/- Read every constant from the selected units and the evidence header.
A supplied expression keeps its own interpretation unit. Check the actual
production state, including the HashMap, against this ordered list. -/
namespace F0029.Instance
open _root_.Surface _root_.Surface.Check
set_option maxHeartbeats 1400000

def Witness.constantKeys {g name} : Witness g name → List String
  | .ordinary x => x.source.plan.constants.map Machine.Function.key
  | .constrained x => x.source.base.plan.constants.map Machine.Function.key

namespace Constants

abbrev Row := String × ConstDef

def read (bs : List Frame.Binding) (u : SrcUnit) (i : Nat) (c : ConstItem) :
    Option Row := do
  let key := u.pre ++ c.name.text
  if let some v := c.value then return (key,⟨c,i,some v,i,false⟩)
  if i == 0 then
    let [b] := bs.filter (·.id.text == c.name.text) | none
    return (key,⟨c,i,some b.expr,i,true⟩)
  let (useItem,parent) ← u.used
  let [v] := useItem.givens.filterMap (fun
    | .const x v _ => if x.text == c.name.text then some v else none
    | _ => none) | none
  return (key,⟨c,i,some v,parent,false⟩)

def rows (bs : List Frame.Binding) (us : Array SrcUnit) : Option (List Row) := do
  let groups ← us.toList.zipIdx.mapM fun (u,i) => (constItems u.file).mapM (read bs u i)
  return groups.flatten

def table (rs : List Row) : Std.HashMap String ConstDef :=
  rs.foldl (fun t p => t.insert p.1 p.2) {}

def view (s : St) (rs : List Row) : St :=
  {s with consts := table rs, constOrder := rs.map Prod.fst}

theorem lookup (rs : List Row) (k : String) :
    (table rs).get? k = rs.reverse.lookup k := by
  suffices ∀ ys : List Row, (table ys.reverse).get? k = ys.lookup k by
    simpa using this rs.reverse
  intro ys
  induction ys with
  | nil => simp [table]
  | cons p xs ih =>
    have step : table (p :: xs).reverse = (table xs.reverse).insert p.1 p.2 := by
      simp [table]
    rw [step,Std.HashMap.get?_insert,ih]
    obtain ⟨x,v⟩ := p
    simp only [List.lookup_cons]
    rw [BEq.comm]
    cases k == x <;> rfl

/-- The ordinary checker qualifies names in the value unit. This is
exactly the syntactic scan in declareConsts false, not semantic support. -/
def mentions (us : Array SrcUnit) (d : ConstDef) : List String :=
  ((d.value.map namesIn).getD []).map (us[d.valueUnit]!.pre ++ ·)

def ordered (us : Array SrcUnit) : List Row → Bool
  | [] => true
  | p :: ps => !(p :: ps).any (fun q => (mentions us p.2).contains q.1) && ordered us ps

def Prior (us : Array SrcUnit) (rs : List Row) : Prop :=
  ∀ left p right, rs = left ++ p :: right →
    ∀ k ∈ mentions us p.2, k ∈ rs.map Prod.fst → k ∈ left.map Prod.fst

theorem prior {us rs} (h : ordered us rs = true) : Prior us rs := by
  intro left p right eq k ref mem
  subst rs
  have tail : ordered us (p :: right) = true := by
    clear mem
    induction left with
    | nil => exact h
    | cons x xs ih => exact ih (Bool.and_eq_true_iff.mp h).2
  rw [List.map_append,List.mem_append] at mem
  refine mem.resolve_right ?_
  intro occurs
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp occurs
  have no := (Bool.and_eq_true_iff.mp tail).1
  have yes : (p :: right).any (fun q => (mentions us p.2).contains q.1) = true :=
    List.any_eq_true.mpr ⟨q,hq,List.contains_iff_mem.mpr ref⟩
  rw [yes] at no
  contradiction

def finish (s : St) : Except Diag (ModelInfo × St) := do
  let (info,st) ← Names.afterBindings.run s
  return (info,{st with effects := []})

theorem continueAt {s t : St} (cs : (declareConsts false).run s = .ok ((),t))
    (gs : checkGivens.run t = .ok ((),t)) : Names.finish s = finish t := by
  have eq : Names.rest.run s = Names.afterBindings.run t := by
    unfold Names.rest
    rw [StateT.run_bind,cs]
    change (checkGivens >>= fun _ => Names.afterBindings).run t = _
    rw [StateT.run_bind,gs]
    rfl
  unfold Names.finish finish
  rw [eq]

variable {g : Graph} {name : String} {w : Witness g name} {f : SourceFile}
  {m : ModelItem} {us : Array SrcUnit} {b : Names.Book} {rs : List Row}

structure Bound (w : Witness g name) (f : SourceFile) (m : ModelItem)
    (us : Array SrcUnit) (b : Names.Book) (rs : List Row) : Prop where
  types : Names.Declared w f m us b
  source : rows w.header.given us = some rs
  success : (declareConsts false).run (b.view (start g f m us)) =
    .ok ((),view (b.view (start g f m us)) rs)
  givens : checkGivens.run (view (b.view (start g f m us)) rs) =
    .ok ((),view (b.view (start g f m us)) rs)
  checker : checkModelInfo g name true false = finish (view (b.view (start g f m us)) rs)
  keys : (view (b.view (start g f m us)) rs).constOrder = w.constantKeys
  unique : (rs.map Prod.fst).Nodup
  dependencies : Prior us rs
  exact : ∀ k, (view (b.view (start g f m us)) rs).consts.get? k = rs.reverse.lookup k

theorem bind (types : Names.Declared w f m us b)
    (source : rows w.header.given us = some rs)
    (cs : (declareConsts false).run (b.view (start g f m us)) =
      .ok ((),view (b.view (start g f m us)) rs))
    (gs : checkGivens.run (view (b.view (start g f m us)) rs) =
      .ok ((),view (b.view (start g f m us)) rs))
    (keys : rs.map Prod.fst = w.constantKeys)
    (unique : (rs.map Prod.fst).Nodup) (schedule : ordered us rs = true) :
    Bound w f m us b rs :=
  ⟨types,source,cs,gs,types.checker.trans (continueAt cs gs),keys,unique,
    prior schedule,lookup rs⟩

run_cmd Induction.audit ``bind
end Constants
end F0029.Instance
