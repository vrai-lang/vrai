import SpecializationGeneralBounds

/-! A shared range key is read twice, with different raw endpoint syntax.
Exercise the production checker, including its ordinary span table. -/
namespace Independence.General
open Surface Check

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option cbv.warning false

structure Tables (s : St) : Prop where
  names : ∀ k, s.boundNames.getD k k = k
  entries : ∀ k v, s.boundExprs.get? k = some v →
    ∃ n, effective v = some n ∧ k.toInt? = some n

def BoundRead (s : St) (b : Endpoint) :=
  s.boundNames.get? b.key = some b.key ∧
    (s.boundExprs.get? b.key).bind effective = some b.number

theorem Tables.write (h : Tables s) (b : Endpoint) (num : b.key.toInt? = some b.number) :
    Tables (General.write s b) := by
  constructor
  · intro k
    simp only [General.write]
    split
    · exact h.names k
    · rw [Std.HashMap.getD_insert,h.names]
      split
      · exact beq_iff_eq.mp ‹_›
      · rfl
  · intro k v
    simp only [General.write]
    split
    · exact h.entries k v
    · rw [Std.HashMap.get?_insert]
      split
      next eq =>
        intro hv
        cases hv
        rw [← beq_iff_eq.mp eq]
        exact ⟨_,rfl,num⟩
      · exact h.entries k v

theorem Tables.current (h : Tables s) (b : Endpoint) (num : b.key.toInt? = some b.number) :
    BoundRead (General.write s b) b := by
  constructor
  · simp only [General.write]
    split
    next hit =>
      have same := h.names b.key
      rw [Std.HashMap.contains_eq_isSome_getElem?,Option.isSome_iff_exists] at hit
      obtain ⟨v,hv⟩ := hit
      rw [Std.HashMap.getD_eq_getD_getElem?,hv] at same
      rw [Std.HashMap.get?_eq_getElem?,hv]
      exact congrArg some (show v = b.key from same)
    · simp
  · simp only [General.write]
    split
    next hit =>
      rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,
        Option.isSome_iff_exists] at hit
      obtain ⟨v,hv⟩ := hit
      obtain ⟨n,eq,read⟩ := h.entries _ _ hv
      rw [num] at read
      cases read
      rw [hv]
      exact eq
    · rw [Std.HashMap.get?_insert]
      simp [effective,Endpoint.expr,Endpoint.number]

theorem BoundRead.keep (h : BoundRead s a) (b : Endpoint) :
    BoundRead (write s b) a := by
  obtain ⟨hn,he⟩ := h
  obtain ⟨v,hv,_⟩ := Option.bind_eq_some_iff.mp he
  unfold BoundRead
  simp only [write]
  constructor
  · split
    · exact hn
    · rw [Std.HashMap.get?_insert,hn]
      split
      · exact congrArg some (beq_iff_eq.mp ‹_›)
      · rfl
  · split
    · exact he
    next miss =>
      rw [Std.HashMap.get?_insert]
      split
      next eq =>
        rw [beq_iff_eq.mp eq,Std.HashMap.contains_eq_isSome_getElem?,
            ← Std.HashMap.get?_eq_getElem?,hv] at miss
        exact absurd rfl miss
      · exact he

theorem inUnit_ok {α} {s t : St} {a : α} {m : Check.M α} {u : Nat}
    (ok : m.run {s with cur := u} = .ok (a,t)) :
    (inUnit u m).run s = .ok (a,{t with cur := s.cur}) := by
  simp only [inUnit,StateT.run_bind,StateT.run_get,StateT.run_modify,pure_bind]
  rw [catch_ok _ ok]
  rfl

namespace Regression

def start : St := {model := default,units := #[default,default],record := true}
def closed : Endpoint := ⟨1,⟨4,5⟩,false⟩
def opened : Endpoint := ⟨2,⟨9,10⟩,true⟩

def twice (a b : Endpoint) (u v : Nat) :=
  let s := write {start with cur := u} a
  let t := write {s with cur := v} b
  {t with cur := 0}

def both (a b : Endpoint) (u v : Nat) : M (String × String) := do
  let x ← inUnit u (boundConstAt (checkDepth-2) a.expr a.exclusive)
  let y ← inUnit v (boundConstAt (checkDepth-2) b.expr b.exclusive)
  return (x,y)

theorem run (a b : Endpoint) (u v : Nat) (ha : a.Fits) (hb : b.Fits) :
    (both a b u v).run start = .ok ((a.key,b.key),twice a b u v) := by
  have h : Ordinary {start with cur := u} := by
    refine ⟨rfl,rfl,rfl,?_⟩
    simp [start]
  have hw := h.write a
  have h' : Ordinary {write {start with cur := u} a with cur := v} :=
    ⟨hw.record,hw.plain,hw.synthetic,hw.literals⟩
  unfold both
  refine Chain.afterRun (inUnit_ok (s := start) (endpoint h a ha (checkDepth-6))) ?_
  refine Chain.afterRun (inUnit_ok (u := v) (endpoint h' b hb (checkDepth-6))) ?_
  rfl

/-- Equality of the raw stored expressions would exclude this hit. Ignoring
the exclusivity flag would instead read the exclusive upper bound as 2. -/
theorem sharedKey :
    ∃ s t, (both closed opened 0 1).run start = .ok (("1","1"),s) ∧
      (both opened closed 1 0).run start = .ok (("1","1"),t) ∧
      s.boundExprs.get? "1" = some (closed.expr,0,false) ∧
      t.boundExprs.get? "1" = some (opened.expr,1,true) ∧
      s.boundExprs.get? "1" ≠ t.boundExprs.get? "1" ∧
      BoundRead s opened ∧ BoundRead t closed := by
  have ea : closed.key = "1" := by cbv
  have eb : opened.key = "1" := by cbv
  have ha : closed.Fits := by simp [Endpoint.Fits,closed]
  have hb : opened.Fits := by intro; decide +kernel
  have p := run closed opened 0 1 ha hb
  have q := run opened closed 1 0 hb ha
  rw [ea,eb] at p q
  refine ⟨_,_,p,q,?_⟩
  simp only [BoundRead,twice,write,ea,eb,start,Std.HashMap.contains_empty,
    Std.HashMap.contains_insert,Std.HashMap.get?_insert,beq_self_eq_true,
    Bool.true_or,↓reduceIte,Bool.false_eq_true]
  simp [effective,opened,closed,Endpoint.expr,Endpoint.number]

end Regression
end Independence.General
