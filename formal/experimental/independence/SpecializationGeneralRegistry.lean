import SpecializationGeneralCatalog

/-! The qualified environment after each prefix of the two declaration passes. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

variable {c : Catalog} {α : Type}

def Catalog.register (c : Catalog) (f : Owner → Nat → α) : Nat → Std.HashMap String α
  | 0 => {}
  | i+1 => (c.register f i).insert (c.owner i).key (f (c.owner i) i)

def structureAt (o : Owner) (i : Nat) := (o.item,i)
def implAt (o : Owner) (i : Nat) := [(i,o.impl)]

def Catalog.types (c : Catalog) (n : Nat) :=
  {c.initial with genericStructs := c.register structureAt n}

def Catalog.methods (c : Catalog) (n : Nat) :=
  {c.types c.count with genericImpls := c.register implAt n}

def Catalog.declared (c : Catalog) := c.methods c.count

theorem absent {f : Owner → Nat → α} (k : String)
    (ne : ∀ i, i < n → k ≠ (c.owner i).key) :
    (c.register f n).get? k = none := by
  induction n with
  | zero => simp [Catalog.register]
  | succ n ih =>
    rw [Catalog.register,Std.HashMap.get?_insert,ite_eq_right]
    · exact ih fun i hi => ne i (by omega)
    · exact fun eq => ne n (by omega) (beq_iff_eq.mp eq).symm

theorem Catalog.Well.fresh (h : c.Well) (hi : i < c.count) (f : Owner → Nat → α) :
    (c.register f i).get? (c.owner i).key = none := by
  apply absent
  intro j hj e
  exact Nat.ne_of_gt hj (h.distinct i hi j (by omega) e)

theorem Catalog.Well.present (h : c.Well) (hi : i < c.count) (f : Owner → Nat → α) :
    (c.register f c.count).get? (c.owner i).key = some (f (c.owner i) i) := by
  suffices ∀ n, n ≤ c.count → i < n →
      (c.register f n).get? (c.owner i).key = some (f (c.owner i) i) from
    this _ (Nat.le_refl _) hi
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn hi'
    rw [Catalog.register,Std.HashMap.get?_insert]
    split
    next eq => rw [h.distinct n (by omega) i hi (beq_iff_eq.mp eq)]
    next ne =>
      have : n ≠ i := fun e => ne (by rw [e]; simp)
      exact ih (by omega) (by omega)

theorem missing {m : Std.HashMap String α} {k : String} (h : m.get? k = none) :
    m.contains k = false := by
  rw [Std.HashMap.contains_eq_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,h]
  rfl

theorem bindOk {α β : Type} {ε : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

theorem visit {n : Nat} (s : Nat → St) {a : α}
    {f : Nat → α → M (ForInStep α)}
    (step : ∀ i, i < n → (f i a).run (s i) = .ok (.yield a,s (i+1))) :
    (forIn (List.range n) a f).run (s 0) = .ok (a,s n) := by
  suffices ∀ m i, i + m = n →
      (forIn (List.range' i m) a f).run (s i) = .ok (a,s n) by
    rw [List.range_eq_range']
    exact this n 0 (by omega)
  intro m
  induction m with
  | zero =>
    intro i h
    rw [Nat.add_zero] at h
    subst i
    rfl
  | succ m ih =>
    intro i h
    rw [List.range'_succ,List.forIn_cons]
    exact Chain.afterRun (step i (by omega)) (ih (i+1) (by omega))

theorem Catalog.Well.declareTypes (h : c.Well) :
    Check.declareTypes.run c.initial = .ok ((),c.types c.count) := by
  unfold Check.declareTypes
  refine Chain.afterRun (v := c.initial) (z := c.initial) rfl ?_
  refine Chain.afterRun (v := []) (z := c.initial) rfl ?_
  refine Chain.afterRun (v := c.initial) (z := c.initial) rfl ?_
  have size : c.initial.units.size = c.count := by simp [initial,units]
  rw [size]
  refine Chain.afterRun (visit (n := c.count) (a := []) c.types ?_) rfl
  intro i hi
  have miss := missing (h.fresh hi structureAt)
  refine Chain.afterRun (inUnit_ok (a := []) (t := {c.types (i+1) with cur := i}) ?_) rfl
  refine Chain.afterRun (v := (c.owner i).source) (z := {c.types i with cur := i}) ?_ ?_
  · simp only [unit,StateT.run_bind,StateT.run_get,pure_bind,types,initial,c.unitAt hi]; rfl
  simp only [Owner.source,List.forIn_cons,List.forIn_nil,pure_bind]
  unfold Owner.key at miss
  have decl : (declareGeneric (c.owner i).item.name (c.owner i).item.typeParams).run
      {c.types i with cur := i} = .ok ((),{c.types i with cur := i}) := by
    cases e : (c.owner i).binary <;>
      simp only [Owner.item,Owner.params,e,↓reduceIte,Bool.false_eq_true,
        declareGeneric,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure,
        types,initial,q,unit,c.unitAt hi,Owner.source,ident,miss,
        Std.HashMap.contains_empty,Bool.false_or] <;> rfl
  have ne : (!(c.owner i).item.typeParams.isEmpty) = true := by
    cases e : (c.owner i).binary <;> simp [Owner.item,Owner.params,e]
  simp only [ne,↓reduceIte,StateT.run_bind,decl]
  simp only [StateT.run_get,pure_bind,StateT.run_modify,types,initial,c.unitAt hi,bindOk,
    Owner.source]
  rfl

theorem Catalog.Well.declareCallables (h : c.Well) :
    Check.declareCallables.run (c.types c.count) = .ok ((),c.declared) := by
  unfold Check.declareCallables
  refine Chain.afterRun (v := c.types c.count) (z := c.types c.count) rfl ?_
  have size : (c.types c.count).units.size = c.count := by simp [types,initial,units]
  rw [size]
  refine Chain.afterRun (visit (n := c.count) c.methods ?_) rfl
  intro i hi
  refine Chain.afterRun (inUnit_ok (a := ()) (t := {c.methods (i+1) with cur := i}) ?_) rfl
  have miss : (c.register implAt i).getD (c.owner i).key [] = [] := by
    rw [Std.HashMap.getD_eq_getD_getElem?,← Std.HashMap.get?_eq_getElem?,h.fresh hi]
    rfl
  unfold Owner.key at miss
  have builtin := h.user hi
  have ne : (c.owner i).params.isEmpty = false := by
    unfold Owner.params
    split <;> rfl
  have absent (key : String) : (∅ : Std.HashMap String TypeName).get? key = none := by simp
  simp only [fnItems,monoImpl,builtinHead,unit,q,StateT.run_bind,StateT.run_get,
    StateT.run_pure,StateT.run_modify,pure_bind,Catalog.methods,types,initial,c.unitAt hi,
    Owner.source,List.forIn_cons,List.forIn_nil,Owner.impl,Owner.item,generic,ident,builtin,
    Option.isSome_none,Option.isNone_none,ne,absent,Bool.not_false,Bool.true_or,
    Bool.true_and,Bool.false_or,miss,↓reduceIte,Bool.false_eq_true]
  rfl

theorem Catalog.Well.declarations (h : c.Well) :
    Batch.declarations.run c.initial = .ok ((),c.declared) :=
  Chain.afterRun h.declareTypes h.declareCallables

end Independence.General
