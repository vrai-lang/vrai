import ActionRules

namespace B1.V1.Actions.Rules
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {hs : List Machine.Helper}
    {d fuel : Nat} {e : Expr} {ss : List Stmt}

private def intervalValues (lo hi : Int) :=
  (List.range (hi + 1 - lo).toNat).map fun (i : Nat) => lo + (i : Int)

open TypedTLA in
private theorem sortedInts (xs : List Int) (h : xs.Pairwise (· < ·)) :
    sortVals (xs.map Val.int) = xs.map Val.int ∧
    dedupSorted (xs.map Val.int) = xs.map Val.int := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp h
    obtain ⟨sorted,unique⟩ := ih rest
    cases xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs =>
      have ab := first b (by simp)
      have ne := Int.ne_of_lt ab
      have lt : Val.lt (.int a) (.int b) := by
        change compare a b = .lt
        simp [compare,compareOfLessAndEq,ab]
      constructor
      · rw [List.map_cons,sortVals,sorted,List.map_cons,insertSorted,ite_eq_left lt]
      · rw [List.map_cons,List.map_cons,dedupSorted,ite_eq_right (by simp [ne])]
        exact congrArg (List.cons (.int a)) unique

open TypedTLA in
private theorem intervalOrder (lo hi : Int) :
    sortVals (makeRangeSet lo hi) = (intervalValues lo hi).map Val.int := by
  have asc : (intervalValues lo hi).Pairwise (· < ·) := by
    unfold intervalValues
    exact List.pairwise_lt_range.map _ (by intro a b h; omega)
  obtain ⟨sorted,unique⟩ := sortedInts _ asc
  rw [makeRangeSet]
  split
  · rw [intervalValues,show (hi + 1 - lo).toNat = 0 by omega]; rfl
  · rw [show hi - lo + 1 = hi + 1 - lo by omega,canonSet]
    unfold intervalValues at *
    simp only [List.map_map,Function.comp_def] at *
    rw [sorted,unique,sorted]

private theorem bindAll (xs : List Int) (s : SourceSem.Env) (x : String) :
    SourceSem.mapM' (fun v => SourceSem.Res.ok [s.bind x v (some .int)]) (xs.map SourceSem.Val.int) =
      .ok (xs.map fun z => [s.bind x (.int z) (some .int)]) := by
  induction xs with
  | nil => rfl
  | cons z zs ih => rw [List.map_cons,SourceSem.mapM',ih]; rfl

private theorem runAll (xs : List Int) {x : String} {n depth : Nat} {code : Machine.Step}
    (one : ∀ z : Int, Agrees cs ctx (execute ctx ss e n (s.bind x (.int z) (some .int)))
      (code.run depth (ρ.extend x (.int z)))) :
    Agrees cs ctx
      (SourceSem.Run.concat (((xs.map fun z => [s.bind x (.int z) (some .int)]).flatten).map
        (execute ctx ss e n)))
      (Machine.collect (fun v => code.run depth (ρ.extend x v)) (xs.map TypedTLA.Val.int)) := by
  induction xs with
  | nil => exact ⟨[],by simp,rfl,rfl⟩
  | cons z zs ih => exact (one z).join ih

def rangeBinder (x : Ident) (p q r i j k : Span) (a b : Int) (inc : Bool) : Binder :=
  .mk (.mk (.path ⟨[x],p⟩) q) (.in_ (.mk (.range (.mk (.int a) i) (.mk (.int b) j) inc) r)) k

def rangeTerm (i j : Span) (a b : Int) :=
  Machine.Term.range (Flat.raw (.mk (.int a) i)) (Flat.raw (.mk (.int b) j))

theorem inclusiveChoice {x : Ident} {p q r i j k u sp} {a b : Int}
    (ha : Lex.fits a = true) (hb : Lex.fits b = true)
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (step : Lex.extend env.vars ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: env.vars))
    (body : Sequence cs ctx (push l x.text (some .int))
      {env with vars := ⟨x.text,x.span,.int⟩ :: env.vars} fuel
      (fun c ys => Machine.walk hs true d c ys e) ss e) :
    Walks cs ctx hs l env.vars (d+1) (max 2 fuel + 1)
      (.mk (.any [rangeBinder x p q r i j k a b true] (.block (.mk ss e u))) sp) := by
  obtain ⟨code,hit,typed,go⟩ := body
  obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
  refine ⟨.over x.text (rangeTerm i j a b) code,?_,?_,?_⟩
  · have it : Machine.iterations Machine.expression l true (Flat.names env.vars)
        [rangeBinder x p q r i j k a b true] =
        some (push l x.text (some .int),x.text :: Flat.names env.vars,
          [⟨x.text,rangeTerm i j a b,[]⟩]) := by
      have values : Machine.expression l true (Flat.names env.vars) none
          (.mk (.range (.mk (.int a) i) (.mk (.int b) j) true) r) = some (rangeTerm i j a b) := by rfl
      have notEmpty : x.text ≠ "" := by intro eq; rw [eq] at ne; contradiction
      simp [rangeBinder,Machine.iterations,values,valid,notEmpty,Machine.distinct,guard,
        Machine.hint,Machine.element,push] <;> rfl
    rw [Machine.walk]
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,it,bind,Option.bind_some]
    change (do
      let act ← Machine.statements true (fun c ys => Machine.walk hs true d c ys e)
        ss (push l x.text (some .int)) (Flat.names (⟨x.text,x.span,.int⟩ :: env.vars))
      return Machine.Step.over x.text (rangeTerm i j a b) act) = _
    rw [hit]; rfl
  · intro Γ scope
    obtain ⟨inner⟩ := typed (scope.under step (show shapeOf .int = some .int from rfl))
    have lit (z : Int) (p : Span) :
        Machine.ValueIn Machine.Signatures.empty Γ (Flat.raw (.mk (.int z) p)) .int :=
      .piece (.raw (t := .scalar .int) rfl rfl (.int z (.inl rfl)))
    exact ⟨.over _ (.range (lit a i) (lit b j)) inner⟩
  · intro s ρ rel n enough depth
    obtain ⟨n,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
    have one (z : Int) := go (rel.enter step (.int z) .int (.inr rfl) []) (n+2) (by omega) depth
    have ok {z} (fit : Lex.fits z = true) : SourceSem.inRange z = true := by
      have bounds := of_decide_eq_true fit
      simp [SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,bounds]
    have domain : SourceSem.domain (n+2) ctx s
        (.in_ (.mk (.range (.mk (.int a) i) (.mk (.int b) j) true) r)) =
        .ok ((intervalValues a b).map SourceSem.Val.int) := by
      rw [SourceSem.domain]
      simp only [SourceSem.eval,SourceSem.support,ok ha,ok hb,ite_true]
      simp [SourceSem.ascending,intervalValues,SourceSem.Res.bind,Bind.bind,Pure.pure,Function.comp_def]
    have target : (rangeTerm i j a b).eval depth ρ = .ok (.set (TypedTLA.makeRangeSet a b)) := by
      have lo := of_decide_eq_true ha
      have hi := of_decide_eq_true hb
      simp only [rangeTerm,Machine.Term.eval,Machine.Term.evalIn,Flat.raw,Machine.Site.eval,
        Raw.observeRaw,Raw.literal,lo,hi] <;> rfl
    dsimp only
    rw [SourceSem.run,Machine.Step.run,target]
    simp only [rangeBinder,SourceSem.bindersWith,SourceSem.binderParts,SourceSem.patternName,
      domain,SourceSem.domainTyWith,intervalOrder]
    have bound := bindAll (intervalValues a b) s x.text
    simp only [bind,SourceSem.Res.bind,bound]
    exact runAll (intervalValues a b) one

end B1.V1.Actions.Rules
