import InstanceSweeps

namespace F0029.Instance.Schedule
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (run_root)
set_option maxHeartbeats 1800000
set_option Elab.async false

abbrev Types := List (String × Ty)
def column (ns : Family.Decl.Names) (row : Constants.Row) : String × Ty :=
  (row.1,(Columns.read ns 8 row.2.item.ty).getD .bool)

def install (s : St) (p : String × Ty) : St :=
  {s with constTys := s.constTys.insert p.1 p.2}

theorem bang {α : Type} [Inhabited α] {m : Std.HashMap String α} {k v}
    (h : m.get? k = some v) : m.get! k = v := by
  rw [Std.HashMap.get?_eq_getElem?] at h
  obtain ⟨mem,eq⟩ := Std.HashMap.getElem?_eq_some_iff.mp h
  rw [Std.HashMap.get!_eq_getElem!,getElem!_pos _ _ mem,eq]

theorem typeStep {ns s k} {d : ConstDef} {t} (a : Family.Decl.Scope ns s)
    (stack : s.constStack = []) (present : s.consts.get? k = some d)
    (fresh : s.constTys.get? k = none) (here : d.unit = 0)
    (parsed : Columns.read ns 8 d.item.ty = some t) :
    readType k s (install s (k,t)) := by
  let busy := {s with constStack := k :: s.constStack}
  have bound : Family.Decl.Scope ns busy :=
    ⟨⟨a.cur,a.root,a.subs,a.structs,a.types⟩,a.names⟩
  have read : (tyAt 99999 d.item.ty).run busy = .ok (t,busy) := Columns.checked (Columns.visible bound) 99988 parsed
  have inner := run_root _ _ _ _ bound.cur bound.cur read
  have step : (constTy k d.item.name.span).run s = .ok (t,install s (k,t)) := by
    unfold constTy
    rw [show checkDepth = 99999 + 1 from rfl,constTyAt]
    dsimp only
    simp only [StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind,fresh,
      stack,List.contains_nil,Bool.false_eq_true,↓reduceIte,present,here]
    simp only [busy,stack] at inner
    rw [inner]
    simp only [install,stack]
    rfl
  unfold readType
  dsimp only
  rw [bang present,StateT.run_bind,here,run_root _ _ _ _ a.cur
    (show (install s (k,t)).cur = 0 from a.cur) step]
  rfl

theorem sweepTypes {ns s} (a : Family.Decl.Scope ns s) (stack : s.constStack = [])
    {rs : List Constants.Row} (unique : (rs.map Prod.fst).Nodup)
    (ok : ∀ r ∈ rs, s.consts.get? r.1 = some r.2 ∧ s.constTys.get? r.1 = none ∧
      r.2.unit = 0 ∧ Columns.read ns 8 r.2.item.ty = some (column ns r).2) :
    Walk readType (rs.map Prod.fst) s ((rs.map (column ns)).foldl install s) := by
  induction rs generalizing s with
  | nil => exact .nil _
  | cons r rs ih =>
    obtain ⟨hit,fresh,here,read⟩ := ok r (.head _)
    rw [List.map_cons,List.nodup_cons] at unique
    refine .cons (typeStep a stack hit fresh here read) ?_
    refine ih ⟨⟨a.cur,a.root,a.subs,a.structs,a.types⟩,a.names⟩ stack unique.2 ?_
    intro q hq
    obtain ⟨h,n,t,p⟩ := ok q (.tail _ hq)
    have ne : r.1 ≠ q.1 := fun e => unique.1 (e.symm ▸ List.mem_map.mpr ⟨q,hq,rfl⟩)
    refine ⟨h,?_,t,p⟩
    simp [install,column,Std.HashMap.getElem?_insert,ne]
    simpa using n

theorem lookup (ts : Types) (s : St) (k : String) (empty : s.constTys = {}) :
    (ts.foldl install s).constTys.get? k = ts.reverse.lookup k := by
  suffices ∀ xs : Types, (xs.reverse.foldl install s).constTys.get? k = xs.lookup k by
    simpa using this ts.reverse
  intro xs
  induction xs with
  | nil => simp [empty]
  | cons p xs ih =>
    obtain ⟨x,v⟩ := p
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil,install,
      Std.HashMap.get?_insert,ih,List.lookup_cons]
    rw [BEq.comm]
    cases k == x <;> rfl

theorem scope {g name} {w : Witness g name} {f m us b rs st id fs last}
    (a : Calls.Assigned w f m us b rs st id fs last) :
    Family.Decl.Scope (Fields.ids b) last := by
  rw [a.built.frame]
  have d := a.defined.scope
  exact ⟨⟨d.cur,d.root,d.subs,d.structs,d.types⟩,d.names⟩

run_cmd Induction.audit ``sweepTypes
run_cmd Induction.audit ``lookup
run_cmd Induction.audit ``scope
end F0029.Instance.Schedule
