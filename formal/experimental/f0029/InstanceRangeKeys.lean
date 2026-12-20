import InstanceRangeDefine

/- Reflect any endpoint read in source order. Keys use the inclusive
predecessor for exclusive ranges, but the value keeps the original
expression, unit and flag. -/
namespace F0029.Instance.Ranges
open _root_.Surface Family.Decl
set_option maxHeartbeats 400000
set_option Elab.async false

abbrev Bound := Expr × Nat × Bool

theorem earliest {α : Type} (m : Std.HashMap String α) (k x : String) (b : α) :
    (if m.contains k then m else m.insert k b).get? x =
      (m.get? x).or (if k == x then some b else none) := by
  by_cases eq : k = x
  · subst x
    rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?]
    cases e : m.get? k
    · simp
    · simp only [Option.isSome_some,↓reduceIte,e,Option.or]
  · split <;> simp only [Std.HashMap.get?_insert,beq_eq_false_iff_ne.mpr eq,
      Bool.false_eq_true,↓reduceIte,Option.or_none]

def Literal.extend (r : Literal) (x : String) (old : Option Bound) :=
  let lo := old.or (if toString r.lo == x then some (boundLit r.lo r.lower,0,false) else none)
  let key := if r.inclusive then toString r.hi else toString (r.hi - 1)
  lo.or (if key == x then some (boundLit r.hi r.upper,0,!r.inclusive) else none)

theorem Literal.lookup (r : Literal) (s : Check.St) (x : String) :
    (r.apply s).boundExprs.get? x = r.extend x (s.boundExprs.get? x) := by
  cases eq : r.inclusive <;>
    simp only [apply,eq,Bool.false_eq_true,↓reduceIte,remember,previous,extend] <;>
    erw [earliest,earliest] <;> rfl

def Alias.extend (a : Alias) (x : String) (old : Option Bound) (d : FieldDecl) :=
  match a.column d.ty with
  | some (_,r) => r.extend x old
  | none => old

theorem Alias.lookup (a : Alias) (ds : List FieldDecl) (s : Check.St) (x : String) :
    (ds.foldl a.note s).boundExprs.get? x = ds.foldl (a.extend x) (s.boundExprs.get? x) := by
  induction ds generalizing s with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons,ih,List.foldl_cons]
    unfold note extend
    cases a.column d.ty with
    | none => rfl
    | some v =>
      obtain ⟨t,r⟩ := v
      rw [Literal.lookup]

def keys (a : Alias) (r : StructItem) (x : String) :=
  r.fields.foldl (a.extend x) (a.target.extend x none)

theorem keyAt {a : Alias} {r : StructItem} {i : Nat} {fs : List Check.Field} {s : Check.St}
    (empty : s.boundExprs = {}) (x : String) :
    (complete a r i fs s).boundExprs.get? x = keys a r x := by
  change (r.fields.foldl a.note (a.target.install s a.name.text)).boundExprs.get? _ = _
  rw [a.lookup]
  simp only [Literal.install,Literal.lookup,empty,keys]
  simp

#print axioms keyAt
run_cmd Induction.audit ``keyAt
end F0029.Instance.Ranges
