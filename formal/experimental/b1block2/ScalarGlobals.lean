import ScalarSchedule
import ScalarHelpers

namespace B1.V1
open Surface Lex

-- Invert the existing forIn. Keep the method pass and the accumulator
-- abstract. Only the step for a free declaration is needed.
private theorem prefix_checks {fs : List FnItem} {tail : List Item} {a b : α}
    {step : Item → α → Option (ForInStep α)}
    (run : forIn (fs.map Item.fn ++ tail) a step = some b)
    (checked : ∀ f s r, step (.fn f) s = some r →
      ∃ env out s', r = .yield s' ∧ helper env f = some out) :
    ∀ f ∈ fs, ∃ env out, helper env f = some out := by
  induction fs generalizing a with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons,List.cons_append,List.forIn_cons] at run
    obtain ⟨r,hit,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨env,out,s,rfl,ok⟩ := checked f a r hit
    exact List.forall_mem_cons.mpr ⟨⟨env,out,ok⟩,ih rest⟩

private theorem filtered (xs : List Item) :
    (xs.filterMap fun | .fn f => some f.name.text | _ => none) =
      (globals xs).map (·.name.text) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a <;> simp_all [globals]

theorem Formed.helpers {g c h q} (s : Formed g c h q) :
    ((globals h.items).map (·.name.text)).Nodup ∧
    ∀ f ∈ globals h.items, ∃ env out, helper env f = some out := by
  have pass := s.lexical
  unfold resolveAll at pass
  simp only [bind,Option.bind_eq_some_iff,Option.pure_def,guard_ok] at pass
  obtain ⟨_,_,_,names,_,_,_,run,_⟩ := pass
  simp only [Bool.and_eq_true] at names
  have nd := distinct_keys names.1.1.2
  constructor
  · have nd' := (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2
    rw [← free_order h,← filtered]
    exact nd'
  · apply prefix_checks run
    intro f s r hit
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at hit
    obtain ⟨⟨a,b⟩,eq,rfl⟩ := hit
    exact ⟨_,_,_,rfl,eq⟩

private theorem selectedFn {fs : List FnItem} (nd : (fs.map (·.name.text)).Nodup)
    {f : FnItem} (mem : f ∈ fs) (kind : f.kind == .fn) (noSelf : f.selfParam.isNone) :
    fs.find? (fun x => x.name.text = f.name.text ∧ x.kind == .fn ∧ x.selfParam.isNone) =
      some f := by
  induction fs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨absent,more⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | later
    · simp only [List.find?_cons,kind,noSelf,eq_self,and_self,decide_true]
    · have ne : x.name.text ≠ f.name.text := by
        intro eq
        exact absent (List.mem_map.mpr ⟨_,later,eq.symm⟩)
      simp only [List.find?_cons,ne,false_and,decide_false,ih more later]

-- No assumption of a successful helper pass or distinct formals here.
-- The independently supplied frame must have the original free list.
theorem Formed.lookup {g c h q} (s : Formed g c h q)
    {ctx : SourceSem.Ctx} (frame : ctx.frame.functions = globals h.items)
    {f : FnItem} (mem : f ∈ globals h.items) {us vs} (args : Parameters f.params us vs)
    {x : Ident} {b} (pick : Lex.lookup (vars vs) x.text = some b)
    (p sp n δ) :
    SourceSem.function? ctx f.name.text = some f ∧
    ∃ e u v, SourceSem.bindParams ctx ⟨[],none,[]⟩ f.params us = .ok e ∧ e.self = none ∧
      Same b.kind u v ∧ SourceSem.eval (n+1) ctx e (F0029.Raw.path x p sp) = .ok u ∧
      ∀ ρ, (F0029.Machine.Term.name x.text).evalIn n δ (enter ρ vs) = .ok v := by
  obtain ⟨nd,all⟩ := s.helpers
  obtain ⟨env,out,checked⟩ := all f mem
  refine ⟨?_,helper_lookup checked args pick ctx p sp n δ⟩
  unfold helper at checked
  obtain ⟨_,guarded,_⟩ := Option.bind_eq_some_iff.mp checked
  have ok := guard_ok.mp guarded
  simp only [Bool.and_eq_true] at ok
  rw [SourceSem.function?,frame]
  exact selectedFn nd mem ok.1.1.1.1.1 ok.1.1.2

end B1.V1
