import TypedFrame

namespace B1.V1
open Surface F0029

def formalHints (bs : Lex.Names) :=
  bs.map (fun b => (b.name,(Strict.shapeOf b.kind).getD .bool))

private theorem formalHint {bs : Lex.Names} {x d} (pick : Lex.lookup bs x = some d) :
    (formalHints bs).lookup x = some ((Strict.shapeOf d.kind).getD .bool) := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    by_cases hit : b.name = x
    · subst x
      have eq : b = d := by simpa [Lex.lookup] using pick
      subst d
      simp [formalHints]
    · have later := ih (by simpa [Lex.lookup,hit] using pick)
      change List.lookup x ((b.name,_) :: formalHints bs) = _
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm hit)]
      exact later

private theorem parameterType {t k} (h : Lex.scalar t = some k) :
    (∀ ctx, HasType k (SourceSem.ofType ctx t)) ∧ (Raw.Provider.scalar t).isSome = true ∧
    ∀ l : Machine.Layout, l.ranges = [] → Machine.column l t = Strict.shapeOf k := by
  unfold Lex.scalar at h
  split at h
  · next hi =>
    cases h
    unfold B0.namedType at hi
    split at hi <;> try contradiction
    refine ⟨fun ctx => ?_,?_,fun l empty => ?_⟩
    · rw [SourceSem.ofType,SourceSem.ofTypeAt,eq_of_beq hi]; exact .int
    · rw [Raw.Provider.scalar,eq_of_beq hi]; rfl
    · simp only [Machine.column]; rw [Machine.scalar,Machine.bare,eq_of_beq hi,empty]; rfl
  · split at h
    · next hb =>
      cases h
      unfold B0.namedType at hb
      split at hb <;> try contradiction
      refine ⟨fun ctx => ?_,?_,fun l empty => ?_⟩
      · rw [SourceSem.ofType,SourceSem.ofTypeAt,eq_of_beq hb]; exact .flag
      · rw [Raw.Provider.scalar,eq_of_beq hb]; rfl
      · simp only [Machine.column]; rw [Machine.scalar,Machine.bare,eq_of_beq hb,empty]; rfl
    · contradiction

variable {ps : List Param} {us : List SourceSem.Val} {vs : Values}

private theorem Parameters.sourceTypes (h : Parameters ps us vs) (nd : (keys vs).Nodup)
    {bs s e ctx} (ok : SourceTypes bs s) (bound : SourceSem.bindParams ctx s ps us = .ok e) :
    SourceTypes (vars vs ++ bs) e := by
  induction h generalizing bs s with
  | nil => cases bound; exact ok
  | @cons x t sp k u v ps us vs legal ty same _ ih =>
    let b : Lex.Binder := ⟨x.text,x.span,k⟩
    change (b.name :: keys vs).Nodup at nd
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [SourceSem.bindParams,narrow ty same] at bound
    have head := ok.cons (b := b) (u := u) ((parameterType ty).1 ctx)
    intro y d pick
    change Lex.lookup (b :: (vars vs ++ bs)) y = some d at pick
    rw [commute (b := b) (xs := vars vs) fresh] at pick
    exact ih rest head bound pick

-- The source half of typed binding also works over an existing scope.
theorem Parameters.bindTyped (h : Parameters ps us vs) (nd : (keys vs).Nodup)
    (ctx) {bs s ρ} (ok : Aligned bs s ρ) (ts : SourceTypes bs s) :
    ∃ e, SourceSem.bindParams ctx s ps us = .ok e ∧ e.self = s.self ∧
      Aligned (vars vs ++ bs) e (enter ρ vs) ∧ SourceTypes (vars vs ++ bs) e := by
  obtain ⟨e,bound,self,values⟩ := h.bind nd ctx ok
  exact ⟨e,bound,self,values,h.sourceTypes nd ts bound⟩

theorem Parameters.scalarNames (h : Parameters ps us vs) (l : Machine.Layout)
    (args : List (String × Machine.Shape)) :
    (l.scope ps args).scalarNames = keys vs := by
  induction h with
  | nil => rfl
  | @cons x t sp k u v ps us vs _ ty _ _ ih =>
    simp only [Machine.Layout.scope,Machine.Layout.scalarNames,Machine.Layout.inCallable,
      List.filter_cons,(parameterType ty).2.1,ite_true,List.map_cons] at ih ⊢
    exact congrArg (x.text :: ·) ih

theorem Parameters.signature (h : Parameters ps us vs) (nd : (keys vs).Nodup)
    {l : Machine.Layout} (tags : l.tags = []) (cs : l.constants = []) (ranges : l.ranges = []) :
    Machine.parameters l ps = some (formalHints (vars vs)) := by
  have a : Typed [] ⟨[],none,[]⟩ (fun _ => none) l := Typed.empty tags cs
  have pairs : (ps.mapM fun | .mk x t _ => do
      guard (Machine.variableName l x.text)
      return (x.text,← Machine.column l t)) = some (formalHints (vars vs)) ∧
      (keys vs).all (fun x => !x.isEmpty) = true := by
    clear nd
    induction h with
    | nil => exact ⟨rfl,rfl⟩
    | @cons x t sp k u v ps us vs ok ty same _ ih =>
      obtain ⟨name,ne⟩ := a.variable ok
      have col := (parameterType ty).2.2 l ranges
      rw [List.mapM_cons,ih.1]
      cases same <;> simp [name,guard,col,Strict.shapeOf,formalHints,vars,keys,ne] at ih ⊢ <;>
        exact ih.2
  unfold Machine.parameters
  have names : (formalHints (vars vs)).map Prod.fst = keys vs := by
    simp [keys,formalHints]
  erw [pairs.1]
  simp [Machine.distinct,names,pairs.2,nd,guard]

-- The declarations supply the types, including under an arbitrary
-- caller and arbitrary hidden values left by earlier arguments.
theorem Parameters.typed (h : Parameters ps us vs) (nd : (keys vs).Nodup)
    (ctx) (ρ : TypedTLA.ValEnv) {l : Machine.Layout} (tags : l.tags = [])
    (cs : l.constants = []) :
    ∃ e, SourceSem.bindParams ctx ⟨[],none,[]⟩ ps us = .ok e ∧ e.self = none ∧
      Typed (vars vs) e (enter ρ vs) (l.scope ps (formalHints (vars vs))) := by
  obtain ⟨e,bound,self,ok,types⟩ := h.bindTyped nd ctx (ρ := ρ) (s := ⟨[],none,[]⟩)
    Aligned.empty (by simp [SourceTypes,Lex.lookup])
  rw [List.append_nil] at types ok
  refine ⟨e,bound,self,ok,tags,cs,types,?_⟩
  intro x b pick
  change Hint b.kind ((formalHints (vars vs)).lookup x)
  rw [formalHint pick]
  obtain ⟨_,_,_,kind,_,_⟩ := ok pick
  generalize b.kind = k at kind ⊢
  cases kind <;> exact Or.inr rfl

end B1.V1
