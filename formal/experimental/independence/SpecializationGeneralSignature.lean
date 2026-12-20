import SpecializationGeneralCache

/-! Each signature uses the owner's own substitution and unit. Parameter
types are resolved in source order, including fixed annotations. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

structure Job where
  spec : Spec
  decl : Decl
  slot : Nat

def Job.key (j : Job) := j.spec.key j.decl
def Job.params (j : Job) := (j.decl.env j.spec.arg).map fun p => p.2.type
def Job.signature (j : Job) := Callable.fn j.params j.spec.arg.type
def Job.pending (j : Job) : Pending :=
  ⟨j.spec.unit,.def_ j.slot,j.key,j.decl.fn,j.spec.sub⟩

def Job.declare (j : Job) (s : St) : St :=
  {s with callables := s.callables.insert j.key j.signature
          fnDefs := s.fnDefs.insert j.key (j.decl.fn,j.spec.unit)}

def Job.install (s : St) (j : Job) : St :=
  {j.declare s with pending := s.pending ++ [j.pending]}

variable {s : St} {r : Spec}

theorem argLoop {f : Param → List Ty → M (ForInStep (List Ty))}
    (step : ∀ x (a : Annotation) ts,
      (f (.mk (ident x) a.raw default) ts).run s =
        .ok (.yield (ts ++ [(a.atArg r.arg).type]),s))
    (xs : List (String × Annotation)) (init : List Ty) :
    (forIn (xs.map fun (x,t) => Param.mk (ident x) t.raw default) init f).run s =
      .ok (init ++ (xs.map fun (x,t) => (x,t.atArg r.arg)).map (fun p => p.2.type),s) := by
  induction xs generalizing init with
  | nil => simp only [List.map_nil,List.forIn_nil,List.append_nil]; rfl
  | cons p xs ih =>
    obtain ⟨x,a⟩ := p
    rw [List.map_cons,List.forIn_cons]
    refine Chain.afterRun (step x a init) ?_
    simp only [List.map_cons] at *
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih (init ++ [(a.atArg r.arg).type])

theorem Job.check (j : Job) (h : Builtins s) (sub : s.tySubst = j.spec.sub)
    (u : s.cur = j.spec.unit) (d : Nat) :
    (declareMonoAt (d+3) j.key (.def_ j.slot) j.decl.fn).run s =
      .ok ((),j.declare s) := by
  rw [declareMonoAt.eq_def]
  simp only [Decl.fn,choose,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
  refine Chain.afterRun (argLoop (r := j.spec) (s := s) ?_ j.decl.params []) ?_
  · intro x a ts
    cases a with
    | var => exact Chain.afterRun (lookupT sub (d+1)) rfl
    | fixed t => exact Chain.afterRun (h.ground t d) rfl
  · refine Chain.afterRun (lookupT sub (d+1)) ?_
    simp only [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_modify,declare,u]
    rfl

end Independence.General
