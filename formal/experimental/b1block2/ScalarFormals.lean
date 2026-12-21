import ScalarLookup

namespace B1.V1
open Surface Lex

-- The arguments have already been evaluated here. A relation on values
-- deliberately leaves strict call evaluation to the next checkpoint.
inductive Parameters : List Param → List SourceSem.Val → List (Lex.Binder × TypedTLA.Val) → Prop
  | nil : Parameters [] [] []
  | cons {x : Ident} {t sp k u v ps us vs} :
    allowed x.text = true → scalar t = some k → Same k u v → Parameters ps us vs →
    Parameters (.mk x t sp :: ps) (u :: us) ((⟨x.text,x.span,k⟩,v) :: vs)

abbrev Values := List (Lex.Binder × TypedTLA.Val)

def vars (vs : Values) := vs.map Prod.fst

def keys (vs : Values) := (vars vs).map Lex.Binder.name

def enter (ρ : TypedTLA.ValEnv) (vs : Values) : TypedTLA.ValEnv :=
  vs.foldl (fun r p => r.extend p.1.name p.2) ρ

theorem narrow {k t u v} (ty : scalar t = some k) (same : Same k u v) (ctx) :
    SourceSem.narrow ctx t u = .ok u := by
  unfold scalar at ty
  split at ty
  · next isInt =>
    cases ty
    cases same
    unfold F0029.B0.namedType at isInt
    split at isInt <;> try contradiction
    rw [SourceSem.narrow,SourceSem.ofType,SourceSem.ofTypeAt,eq_of_beq isInt]
    rfl
  · split at ty
    · next isBool =>
      cases ty
      cases same
      unfold F0029.B0.namedType at isBool
      split at isBool <;> try contradiction
      rw [SourceSem.narrow,SourceSem.ofType,SourceSem.ofTypeAt,eq_of_beq isBool]
      rfl
    · contradiction

-- The lexical list is in declaration order. bindParams pushes at the
-- head, so commute exactly one distinct name past the remaining formals.
theorem commute {b : Lex.Binder} {xs : Names} (fresh : b.name ∉ xs.map Lex.Binder.name)
    (ys : Names) (x : String) :
    lookup (b :: (xs ++ ys)) x = lookup (xs ++ b :: ys) x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at fresh
    obtain ⟨ne,rest⟩ := fresh
    rw [List.cons_append,List.cons_append]
    by_cases hit : a.name = x
    · subst x
      simp [lookup,ne]
    · have rev : lookup (b :: (as ++ ys)) x = _ := ih rest
      simpa [lookup,List.find?_cons,hit] using rev

variable {ps : List Param} {us : List SourceSem.Val} {vs : Values}

theorem Parameters.bind (h : Parameters ps us vs) (nd : (keys vs).Nodup)
    (ctx) {bs s ρ} (ok : Aligned bs s ρ) :
    ∃ e, SourceSem.bindParams ctx s ps us = .ok e ∧ e.self = s.self ∧
      Aligned (vars vs ++ bs) e (enter ρ vs) := by
  induction h generalizing bs s ρ with
  | nil => exact ⟨s,rfl,rfl,ok⟩
  | @cons x t sp k u v ps us vs legal ty same _ ih =>
    let b : Lex.Binder := ⟨x.text,x.span,k⟩
    change (b.name :: keys vs).Nodup at nd
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    have head := ok.cons (b := b) legal same (SourceSem.ofType ctx t)
    obtain ⟨e,eq,self,bound⟩ := ih rest head
    refine ⟨e,?_,self,?_⟩
    · rw [SourceSem.bindParams,narrow ty same]
      exact eq
    · intro y d pick
      change lookup (b :: (vars vs ++ bs)) y = some d at pick
      rw [commute (b := b) (xs := vars vs) fresh] at pick
      exact bound pick

theorem Parameters.isolated (h : Parameters ps us vs) (nd : (keys vs).Nodup)
    (ctx) (caller : TypedTLA.ValEnv) :
    ∃ e, SourceSem.bindParams ctx ⟨[],none,[]⟩ ps us = .ok e ∧ e.self = none ∧
      Aligned (vars vs) e (enter caller vs) := by
  simpa using h.bind nd ctx (s := ⟨[],none,[]⟩) (ρ := caller) Aligned.empty

-- A caller local can have the same spelling as a formal. Only legal
-- lexical reads of this body matter. Their values ignore every other
-- binding in the caller, including its previous hidden temporaries.
theorem Same.unique {k u v w} (h : Same k u v) (h' : Same k u w) : v = w := by
  cases h <;> cases h' <;> rfl

theorem Parameters.noncapture (h : Parameters ps us vs) (nd : (keys vs).Nodup)
    (ctx : SourceSem.Ctx) (ρ τ : TypedTLA.ValEnv) {x b} (hit : lookup (vars vs) x = some b) :
    enter ρ vs x = enter τ vs x := by
  obtain ⟨e,he,_,a⟩ := h.isolated nd ctx ρ
  obtain ⟨d,hd,_,b'⟩ := h.isolated nd ctx τ
  cases SourceSem.Res.ok.inj (he.symm.trans hd)
  obtain ⟨_,u,v,k,key,left⟩ := a hit
  obtain ⟨_,u',v',k',key',right⟩ := b' hit
  cases Option.some.inj (key.symm.trans key')
  rw [left,right,k.unique k']

end B1.V1
