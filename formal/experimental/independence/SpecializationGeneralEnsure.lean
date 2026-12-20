import SpecializationGeneralStamp

/-! A fresh instance matches its impl head and stamps exactly its
source methods. Completed slots can subsequently use Ready.hit. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

variable {s : St} {c : Catalog} {q : Call} {r : Spec}

def mark (s : St) (r : Spec) :=
  {alloc s r with monoDone := s.types.size :: s.monoDone}

def extend (s : St) (r : Spec) := install (mark s r) (r.work s.types.size)

theorem matched (r : Spec) (arity : r.tag.isSome = r.owner.binary)
    (s : St) (d : Nat) :
    (forIn (r.owner.impl.tyArgs.zip r.args) (some ([] : List (String × Ty)))
      (fun pair sub => do
        if let some a := sub then
          return .yield (← matchPatAt (d+1) r.unit (r.owner.impl.typeParams.map (·.text))
            pair.1 pair.2 a)
        return .yield sub) : M _).run s = .ok (some r.sub,s) := by
  simp only [Owner.impl,Owner.params,← arity,Spec.args,Spec.sub]
  cases r.tag <;> rfl

theorem ensure (v : q.Valid c) (well : c.Well) (reg : Registry c s)
    (unused : s.types.size ∉ s.monoDone)
    (nd : ((c.spec q).owner.methods.map (c.spec q).key).Nodup)
    (fresh : Vacant s ((c.spec q).owner.methods.map (c.spec q).key)) (d : Nat) :
    (ensureMonoAt (d+5) s.types.size).run (alloc s (c.spec q)) =
      .ok ((),extend s (c.spec q)) := by
  let r := c.spec q
  let t := mark s r
  have arity : r.tag.isSome = r.owner.binary := by
    simpa only [r,Catalog.spec,Option.isSome_map] using v.2.2.1
  have orig : t.monoOrigin.get? s.types.size = some (r.owner.key,r.args) := by
    simp only [t,mark,alloc,Std.HashMap.get?_insert,beq_self_eq_true,↓reduceIte]
    rfl
  have methods : t.genericImpls.get? r.owner.key = some [(r.unit,r.owner.impl)] := by
    change s.genericImpls.get? _ = _
    rw [reg.methods]
    exact well.present v.2.1 implAt
  have clean : (alloc s r).monoDone.contains s.types.size = false := by
    simpa [alloc] using unused
  change (ensureMonoAt _ _).run (alloc s r) = _
  rw [ensureMonoAt.eq_def]
  refine Chain.afterRun (v := alloc s r) (z := alloc s r) rfl ?_
  simp only [clean,↓reduceIte,Bool.false_eq_true]
  refine Chain.afterRun (v := ()) (z := t) rfl ?_
  refine Chain.afterRun (v := t) (z := t) rfl ?_
  rw [orig]
  refine Chain.afterRun (v := t) (z := t) rfl ?_
  rw [methods]
  simp only [List.forIn_cons,List.forIn_nil]
  have len : r.owner.impl.tyArgs.length = r.args.length ∧
      r.sub.length = (r.owner.impl.typeParams.map (·.text)).length := by
    simp only [Owner.impl,Owner.params,← arity,Spec.args,Spec.sub]
    cases r.tag <;> exact ⟨rfl,rfl⟩
  simp only [len.1,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  have hb : Builtins {t with cur := r.unit,tySubst := r.sub} :=
    Registry.builtins (c := c) ⟨reg.units,reg.structs,reg.methods,reg.types⟩ well
      v.2.1 r.disjoint
  have st := stamp (s := t) (allocName s r) hb nd fresh d
  refine Chain.afterRun (v := PUnit.unit) (z := extend s r) ?_ rfl
  refine Chain.afterRun (v := ForInStep.yield PUnit.unit) (z := extend s r) ?_ rfl
  refine Chain.afterRun (matched r arity t (d+3)) ?_
  simp only [len.2,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
  exact Chain.afterRun st rfl

end Independence.General
