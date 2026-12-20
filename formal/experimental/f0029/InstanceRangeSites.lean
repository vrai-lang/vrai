import InstanceRangeDefine

/- A range annotation records both endpoints. Reflect those writes instead
of assuming that the type ledger is empty at the constant definition. -/
namespace F0029.Instance.Ranges
open _root_.Surface _root_.Surface.Check Family.Decl
set_option maxHeartbeats 400000
set_option Elab.async false

def site (p : Span) := (0,p.lo,p.hi)

def Literal.touches (r : Literal) (p : Span) :=
  site r.upper == site p || site r.lower == site p

theorem Literal.siteAt (r : Literal) (s : St) (p : Span) :
    (r.apply s).tyAt.get? (site p) =
      if r.touches p then some .int else s.tyAt.get? (site p) := by
  cases eq : r.inclusive <;>
    simp only [apply,eq,Bool.false_eq_true,↓reduceIte,remember,previous,noteInt,
      touches,site,Std.HashMap.get?_insert] <;>
    simp only [Bool.or_eq_true] <;> split <;> simp_all only [Bool.false_eq_true,true_or,false_or,↓reduceIte]

def Alias.touches (a : Alias) (p : Span) (f : FieldDecl) :=
  ((a.column f.ty).map (fun r => r.2.touches p)).getD false

theorem Alias.siteAt (a : Alias) (ds : List FieldDecl) (s : St) (p : Span) :
    (ds.foldl a.note s).tyAt.get? (site p) =
      if ds.any (a.touches p) then some .int else s.tyAt.get? (site p) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons,ih,List.any_cons]
    unfold note touches
    cases a.column d.ty with
    | none => rfl
    | some pair =>
      obtain ⟨t,r⟩ := pair
      simp only [Literal.siteAt,Option.map_some,Option.getD_some]
      simp only [Bool.or_eq_true]
      split <;> simp_all only [Bool.false_eq_true,or_true,or_false,↓reduceIte]

theorem siteAt {a : Alias} {r : StructItem} {i : Nat} {fs : List Check.Field} {s : St}
    (p : Span) (empty : s.tyAt = {}) :
    (complete a r i fs s).tyAt.get? (site p) =
      if r.fields.any (a.touches p) || a.target.touches p then some .int else none := by
  change (r.fields.foldl a.note (a.target.install s a.name.text)).tyAt.get? _ = _
  rw [a.siteAt]
  simp only [Literal.install,Literal.siteAt,empty]
  cases r.fields.any (a.touches p) <;> cases a.target.touches p <;> simp

#print axioms siteAt
run_cmd Induction.audit ``siteAt
end F0029.Instance.Ranges
