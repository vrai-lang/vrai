import SpecializationGeneralQueue

/-! Substitute each parameter and build the scope used by defineMono.
Names are distinct and reserved law-copy methods are excluded. -/
namespace Independence.General
open Surface Check Selector F0029.Raw.Provider.Controls


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option pp.maxSteps 300

abbrev Bindings := List (String × Ty × Opaque)
abbrev Params := List (String × Annotation)

def bindOne (a : Selector.Arg) (x : String × Annotation) : String × Ty × Opaque :=
  (x.1,(x.2.atArg a).type,.none)

def bindings (a : Selector.Arg) (xs : Params) := (xs.map (bindOne a)).reverse

def Job.scopes (j : Job) : Independence.Body.Scopes := [bindings j.spec.arg j.decl.params]

def fnScope (i : Nat) (env : Bindings) : Check.Body :=
  {ctx := .fn,owner := some (.def_ i),scopes := [env]}

theorem noOpaque (a : Annotation) : Opaque.ofType a.raw = .none := by
  cases a with
  | var => rfl
  | fixed t => cases t <;> rfl

theorem bindLoop {s : St} (i : Nat) (a : Selector.Arg)
    {f : Param × Ty → Check.Body → M (ForInStep Check.Body)}
    (step : ∀ (x : String) (b : Annotation) (env : Bindings), env.lookup x = none →
      (f (.mk (ident x) b.raw default,(b.atArg a).type) (fnScope i env)).run s =
        .ok (.yield (fnScope i (bindOne a (x,b) :: env)),s))
    (xs : Params) (env : Bindings)
    (nd : (xs.map Prod.fst).Nodup)
    (fresh : ∀ x ∈ xs.map Prod.fst, env.lookup x = none) :
    (forIn ((xs.map fun (x,b) => Param.mk (ident x) b.raw default).zip
      ((xs.map fun (x,b) => (x,b.atArg a)).map fun p => p.2.type)) (fnScope i env) f).run s =
      .ok (fnScope i (bindings a xs ++ env),s) := by
  induction xs generalizing env with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨x,b⟩ := p
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.map_cons] at fresh
    simp only [List.map_cons,List.zip_cons_cons,List.forIn_cons]
    refine Chain.afterRun (step x b env (fresh x List.mem_cons_self)) ?_
    have disjoint : ∀ y ∈ xs.map Prod.fst, List.lookup y (bindOne a (x,b) :: env) = none := by
      intro y m
      have ne : y ≠ x := fun eq => nd.1 (eq ▸ m)
      simp only [bindOne,List.lookup_cons,beq_eq_false_iff_ne.mpr ne,fresh _ (List.mem_cons_of_mem _ m)]
    simp only [bindings,List.map_cons,List.reverse_cons,List.append_assoc,List.cons_append,List.nil_append]
    exact ih _ nd.2 disjoint

variable {s : St} {j : Job}

/-- The body that the production parameter loop creates, including
the run-local receiver and the scopes used by selector typing. -/
def Job.body (j : Job) := fnScope j.slot (bindings j.spec.arg j.decl.params)

theorem Job.define (sig : j.Listed s) (nd : (j.decl.params.map Prod.fst).Nodup)
    (ordinary : j.decl.method.startsWith "__law_" = false) :
    (defineMono j.pending).run s =
      ((do
        modify fun z => {z with within := some j.key,inMono := true,synthetic := false}
        withSelfTy (some (.def_ j.slot)) <| withBody j.body do
          let _ ← fnBlock (.mk [] j.decl.tail default) j.spec.arg.type
          pure ()
        modify fun z => {z with within := none,inMono := false,synthetic := false}) :
        Check.M Unit).run s := by
  unfold defineMono
  refine Chain.afterRun (v := s) (z := s) rfl ?_
  simp only [Job.pending,sig.1,Job.signature,Decl.fn,choose,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte]
  simp only [pure_bind,lawCopy,ident,ordinary,Option.any_none,Bool.false_or,↓reduceIte]
  refine Chain.afterRun (bindLoop (s := s) j.slot j.spec.arg ?_ j.decl.params [] nd
    (by simp)) ?_
  · intro x b env fresh
    have head : (fnScope j.slot env).scopes.head! = env := rfl
    simp only [ident,head,fresh,noOpaque]
    rfl
  · rw [List.append_nil]
    rfl

end Independence.General
