import ActionRules

namespace B1.V1.Actions.Rules
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {hs : List Machine.Helper}
    {d fuel : Nat} {source : AnyBody}

def intervalValues (lo hi : Int) :=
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
theorem intervalOrder (lo hi : Int) :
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

theorem bindAll (xs : List Int) (s : SourceSem.Env) (x : String) (ty : Option SourceSem.VTy) :
    SourceSem.mapM' (fun v => SourceSem.Res.ok [s.bind x v ty]) (xs.map SourceSem.Val.int) =
      .ok (xs.map fun z => [s.bind x (.int z) ty]) := by
  induction xs with
  | nil => rfl
  | cons z zs ih => rw [List.map_cons,SourceSem.mapM',ih]; rfl

private theorem runAll (xs : List Int) {x : String} {ty : Option SourceSem.VTy} {n depth : Nat} {code : Machine.Step}
    (one : ∀ z : Int, Agrees cs ctx (runBound ctx source n (s.bind x (.int z) ty))
      (code.run depth (ρ.extend x (.int z)))) :
    Agrees cs ctx
      (SourceSem.Run.concat (((xs.map fun z => [s.bind x (.int z) ty]).flatten).map
        (runBound ctx source n)))
      (Machine.collect (fun v => code.run depth (ρ.extend x v)) (xs.map TypedTLA.Val.int)) := by
  induction xs with
  | nil => exact ⟨[],by simp,rfl,rfl⟩
  | cons z zs ih => exact (one z).join ih

def rangeBinder (x : Ident) (p q r i j k : Span) (a b : Int) (inc : Bool) : Binder :=
  .mk (.mk (.path ⟨[x],p⟩) q) (.in_ (.mk (.range (.mk (.int a) i) (.mk (.int b) j) inc) r)) k

def lastValue (b : Int) (inc : Bool) := if inc then b else b - 1

def rangeTerm (i j : Span) (a b : Int) (inc : Bool) :=
  Machine.interval (Flat.raw (.mk (.int a) i)) (Flat.raw (.mk (.int b) j)) inc

theorem intervalEvidence {Φ Γ i j a b inc} :
    Nonempty (Machine.ValueIn Φ Γ (rangeTerm i j a b inc) (.set .int)) := by
  have lit {Γ} (z : Int) (p : Span) :
      Machine.ValueIn Φ Γ (Flat.raw (.mk (.int z) p)) .int :=
    .piece (.raw (t := .scalar .int) rfl rfl (.int z (.inl rfl)))
  have name {Γ : Machine.Context} {x} (hit : Γ x = some .int) :
      Machine.ValueIn Φ Γ (.name x) .int :=
    .piece (.raw (t := .scalar .int) (by simp [Machine.other,Raw.path,hit,guard,Machine.Shape.scalar?])
      rfl (.localVar ⟨x,default⟩ .int (by simp [Machine.Site.scope,Machine.Context.raw,hit,
        Machine.Shape.scalar?]) (.inl rfl)))
  cases inc
  · let inner := Machine.Context.extend (Machine.Context.extend Γ "#lo" .int) "#hi" .int
    have lo := name (show inner "#lo" = some .int by simp [inner,Machine.Context.extend])
    have hi := name (show inner "#hi" = some .int by simp [inner,Machine.Context.extend])
    exact ⟨.bind _ (lit a i) (.bind _ (lit b j)
      (.select (.eq hi (lit (-9223372036854775808) default)) (.emptySet .int)
        (.range lo (.sub hi (lit 1 default)))))⟩
  · exact ⟨.range (lit a i) (lit b j)⟩

theorem runInterval {a b : Int} (ha : Lex.fits a = true) (hb : Lex.fits b = true)
    (i j inc depth δ ρ) : (rangeTerm i j a b inc).evalIn depth δ ρ =
      .ok (.set (TypedTLA.makeRangeSet a (lastValue b inc))) := by
  have lit {z : Int} (fit : Lex.fits z = true) (p : Span) (env : TypedTLA.ValEnv) :
      (Flat.raw (.mk (.int z) p)).evalIn depth δ env = .ok (.int z) := by
    have bounds := of_decide_eq_true fit
    simp only [Flat.raw,Machine.Term.evalIn,Machine.Site.eval,Raw.observeRaw,
      Raw.literal,bounds] <;> rfl
  cases inc
  · let inner := (ρ.extend "#lo" (.int a)).extend "#hi" (.int b)
    have low := machine_name (show inner "#lo" = some (.int a) by
      simp [inner,TypedTLA.ValEnv.extend]) depth δ
    have high := machine_name (show inner "#hi" = some (.int b) by
      simp [inner,TypedTLA.ValEnv.extend]) depth δ
    have test : (Machine.Term.eq (.name "#hi") (.int (-9223372036854775808))).evalIn
        depth δ inner = .ok (.bool (decide (b = -9223372036854775808))) := by
      rw [Machine.Term.evalIn,high]
      change TypedTLA.EvalRes.ok (.bool (decide (TypedTLA.Val.int b = .int (-9223372036854775808)))) = _
      simp
    simp only [rangeTerm,Machine.interval,Bool.false_eq_true,ite_false]
    rw [Machine.Term.evalIn,lit ha]
    dsimp only
    rw [Machine.Term.evalIn,lit hb]
    dsimp only
    rw [Machine.Term.evalIn,test]
    by_cases edge : b = -9223372036854775808
    · rw [decide_eq_true edge]
      have empty : lastValue b false < a := by
        have := of_decide_eq_true ha
        change b - 1 < a
        omega
      rw [TypedTLA.makeRangeSet,ite_eq_left empty]; rfl
    · rw [decide_eq_false edge]
      have pred : (Machine.Term.sub (.name "#hi") (.int 1)).evalIn depth δ inner =
          .ok (.int (b-1)) := by
        rw [Machine.Term.evalIn,high]
        change Raw.literal (b-1) = _
        have := of_decide_eq_true hb
        unfold Raw.literal
        rw [ite_eq_left (by omega)]
      dsimp only
      rw [Machine.Term.evalIn,low,pred] <;> rfl
  · simp only [rangeTerm,Machine.interval,ite_true]
    rw [Machine.Term.evalIn,lit ha,lit hb] <;> rfl

theorem rangeDomain {a b : Int} (ha : Lex.fits a = true) (hb : Lex.fits b = true)
    (i j inc r n) : SourceSem.domain (n+2) ctx s
      (.in_ (.mk (.range (.mk (.int a) i) (.mk (.int b) j) inc) r)) =
      .ok ((intervalValues a (lastValue b inc)).map SourceSem.Val.int) := by
  have ok {z} (fit : Lex.fits z = true) : SourceSem.inRange z = true := by
    have bounds := of_decide_eq_true fit
    simp [SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,bounds]
  rw [SourceSem.domain]
  simp only [SourceSem.eval,SourceSem.support,ok ha,ok hb,ite_true]
  cases inc <;> simp [SourceSem.ascending,intervalValues,SourceSem.Res.bind,Bind.bind,
    Pure.pure,Function.comp_def,lastValue]

theorem domainChoice {x : Ident} {inc : Bool} {p q r i j k sp} {a b : Int}
    (ha : Lex.fits a = true) (hb : Lex.fits b = true)
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (step : Lex.extend env.vars ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: env.vars))
    (body : BoundBody cs ctx hs d (push l x.text (some .int))
      (⟨x.text,x.span,.int⟩ :: env.vars) fuel source) :
    Walks cs ctx hs l env.vars (d+1) (max 2 fuel + 1)
      (.mk (.any [rangeBinder x p q r i j k a b inc] source) sp) := by
  obtain ⟨code,hit,typed,go⟩ := body
  obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
  refine ⟨.over x.text (rangeTerm i j a b inc) code,?_,?_,?_⟩
  · have it : Machine.iterations Machine.expression l true (Flat.names env.vars)
        [rangeBinder x p q r i j k a b inc] =
        some (push l x.text (some .int),x.text :: Flat.names env.vars,
          [⟨x.text,rangeTerm i j a b inc,[]⟩]) := by
      have values : Machine.expression l true (Flat.names env.vars) none
          (.mk (.range (.mk (.int a) i) (.mk (.int b) j) inc) r) = some (rangeTerm i j a b inc) := by rfl
      have notEmpty : x.text ≠ "" := by intro eq; rw [eq] at ne; contradiction
      cases inc <;> simp [rangeBinder,Machine.iterations,values,valid,notEmpty,Machine.distinct,guard,
        Machine.hint,Machine.element,push] <;> rfl
    exact readIteration it hit
  · intro Γ scope
    obtain ⟨inner⟩ := typed (scope.under step (show shapeOf .int = some .int from rfl))
    obtain ⟨evidence⟩ := intervalEvidence (Φ := Machine.Signatures.empty) (Γ := Γ) (i := i) (j := j) (a := a) (b := b) (inc := inc)
    exact ⟨.over _ evidence inner⟩
  · intro s ρ rel n enough depth
    obtain ⟨n,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
    have one (z : Int) := go (rel.enter step (.int z) .int (.inr rfl) []) (n+2) (by omega) depth
    have domain := rangeDomain (ctx := ctx) (s := s) ha hb i j inc r n
    have target : (rangeTerm i j a b inc).eval depth ρ = _ :=
      runInterval ha hb i j inc depth (fun _ => none) ρ
    dsimp only
    rw [SourceSem.run,Machine.Step.run,target]
    simp only [rangeBinder,SourceSem.bindersWith,SourceSem.binderParts,SourceSem.patternName,
      domain,SourceSem.domainTyWith,intervalOrder]
    have bound := bindAll (intervalValues a (lastValue b inc)) s x.text (some .int)
    simp only [bind,SourceSem.Res.bind,bound]
    cases source <;> exact runAll (intervalValues a (lastValue b inc)) one

def inclusiveBinder (x : Ident) (p q r k : Span) (a b : Expr) : Binder :=
  .mk (.mk (.path ⟨[x],p⟩) q) (.in_ (.mk (.range a b true) r)) k

/-- Both endpoints run in the original environment, before any iteration. -/
theorem inclusiveChoice {x : Ident} {p q r k sp a b u v ta tb}
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (step : Lex.extend env.vars ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: env.vars))
    (lo : Emitted (.method cs) ctx l env.vars a .int u 255 (some .int) ta)
    (hi : Emitted (.method cs) ctx l env.vars b .int v 255 (some .int) tb)
    (body : BoundBody cs ctx hs d (push l x.text (some .int))
      (⟨x.text,x.span,.int⟩ :: env.vars) fuel source) :
    Walks cs ctx hs l env.vars (d+1) (max (max (2*u.expanded) (2*v.expanded) + 1) fuel + 1)
      (.mk (.any [inclusiveBinder x p q r k a b] source) sp) := by
  obtain ⟨code,hit,typed,go⟩ := body
  obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
  refine ⟨.over x.text (.range ta tb) code,?_,?_,?_⟩
  · refine readIteration (t := .range ta tb) ?_ hit
    have values : Machine.expression l true (Flat.names env.vars) none
        (.mk (.range a b true) r) = some (.range ta tb) := by
      rw [Machine.expression,Machine.visit]
      have low : Machine.visit 255 l true (Flat.names env.vars) (some .int) a = some ta := lo.read
      have high : Machine.visit 255 l true (Flat.names env.vars) (some .int) b = some tb := hi.read
      simp [low,high,Machine.interval]
    have notEmpty : x.text ≠ "" := by intro eq; rw [eq] at ne; contradiction
    simp [inclusiveBinder,Machine.iterations,values,valid,notEmpty,Machine.distinct,guard,
      Machine.hint,Machine.element,push] <;> rfl
  · intro Γ scope
    obtain ⟨sl,hl,left,_⟩ := lo.infer scope Machine.Signatures.empty
    obtain ⟨sr,hr,right,_⟩ := hi.infer scope Machine.Signatures.empty
    cases Option.some.inj (show some Machine.Shape.int = some sl from hl)
    cases Option.some.inj (show some Machine.Shape.int = some sr from hr)
    obtain ⟨inner⟩ := typed (scope.under step (show shapeOf .int = some .int from rfl))
    exact ⟨.over _ (.range left right) inner⟩
  · intro s ρ rel n enough depth
    obtain ⟨n,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    have one (z : Int) := go (rel.enter step (.int z) .int (.inr rfl) []) (n+1) (by omega) depth
    have left := (lo.uniform rel).run [] n (by omega) depth (fun _ => none)
    have right := (hi.uniform rel).run [] n (by omega) depth (fun _ => none)
    change Related _ _ (ta.evalIn depth (fun _ => none) ρ) at left
    change Related _ _ (tb.evalIn depth (fun _ => none) ρ) at right
    dsimp only
    rw [SourceSem.run,Machine.Step.run]
    simp only [inclusiveBinder,SourceSem.bindersWith,SourceSem.binderParts,SourceSem.patternName,
      SourceSem.domain,SourceSem.domainTyWith,Machine.Term.eval,Machine.Term.evalIn]
    generalize SourceSem.eval n ctx s a = la, ta.evalIn depth (fun _ => none) ρ = ma at left ⊢
    generalize SourceSem.eval n ctx s b = lb, tb.evalIn depth (fun _ => none) ρ = mb at right ⊢
    cases left with
    | fault => exact ⟨[],by simp,rfl,rfl⟩
    | ok lower =>
      cases right with
      | fault => cases lower; exact ⟨[],by simp,rfl,rfl⟩
      | ok upper =>
        cases lower with
        | int i =>
          cases upper with
          | int j =>
            have asc : SourceSem.ascending i j true =
                (intervalValues i j).map SourceSem.Val.int := by
              simp [SourceSem.ascending,intervalValues,Function.comp_def]
            have bound := bindAll (intervalValues i j) s x.text (some .int)
            simp only [bind,SourceSem.Res.bind,asc,pure,bound,intervalOrder]
            cases source <;> exact runAll (intervalValues i j) one

def typedBinder (x : Ident) (p q r i j k : Span) (a b : Int) (inc : Bool) : Binder :=
  .mk (.mk (.path ⟨[x],p⟩) q) (.type (.mk (.range (.mk (.int a) i) (.mk (.int b) j) inc) r)) k

private theorem literalBound {a : Int} (fit : Lex.fits a = true) (p) :
    Machine.literalBound (.mk (.int a) p) = some a := by
  have bounds := of_decide_eq_true fit
  simp [Machine.literalBound,Raw.literal,bounds]

def typedTerm (i j : Span) (a b : Int) (inc : Bool) :=
  let upper := Flat.raw (.mk (.int b) j)
  Machine.Term.range (Flat.raw (.mk (.int a) i))
    (if inc then upper else .sub upper (.int 1))

theorem sourceBounds {a b : Int} {inc : Bool} (ha : Lex.fits a = true) (hb : Lex.fits b = true)
    (top : Lex.fits (lastValue b inc) = true) (i j) :
    SourceSem.boundOf (.mk (.int a) i) (.mk (.int b) j) inc = .ok (a,lastValue b inc) := by
  have ok {z} (fit : Lex.fits z = true) : SourceSem.inRange z = true := by
    have bounds := of_decide_eq_true fit
    simp [SourceSem.inRange,SourceSem.minI64,SourceSem.maxI64,bounds]
  cases inc
  · change Lex.fits (b-1) = true at top
    simp only [SourceSem.boundOf,SourceSem.literalInt,ok ha,ok hb,Bool.false_eq_true,ite_false,
      ite_true,bind,SourceSem.Res.bind,SourceSem.checkedInt,ok top] <;> rfl
  · simp only [SourceSem.boundOf,SourceSem.literalInt,ok ha,ok hb,ite_true] <;> rfl

theorem typedIterations {x : Ident} {p q r i j k} {a b : Int} {inc : Bool}
    (ha : Lex.fits a = true) (hb : Lex.fits b = true) (top : Lex.fits (lastValue b inc) = true)
    (valid : Machine.variableName l x.text = true) (ne : x.text.isEmpty = false)
    (visit : Machine.Reader) (names : List String) :
    Machine.iterations visit l true names [typedBinder x p q r i j k a b inc] =
      some (push l x.text none,x.text :: names,[⟨x.text,typedTerm i j a b inc,[]⟩]) := by
  have notEmpty : x.text ≠ "" := by intro eq; rw [eq] at ne; contradiction
  cases inc
  · have safe : b > -9223372036854775808 := by
      change Lex.fits (b-1) = true at top
      have := of_decide_eq_true top
      omega
    simp [typedBinder,Machine.iterations,Machine.binder,literalBound ha,literalBound hb,
      valid,notEmpty,Machine.distinct,guard,push,safe,typedTerm,Flat.raw] <;> rfl
  · simp [typedBinder,Machine.iterations,Machine.binder,literalBound ha,literalBound hb,
      valid,notEmpty,Machine.distinct,guard,push,typedTerm,Flat.raw] <;> rfl

theorem typedEvidence {Γ Φ i j a b inc} :
    Nonempty (Machine.ValueIn Φ Γ (typedTerm i j a b inc) (.set .int)) := by
  have lit (z : Int) (p : Span) :
      Machine.ValueIn Φ Γ (Flat.raw (.mk (.int z) p)) .int :=
    .piece (.raw (t := .scalar .int) rfl rfl (.int z (.inl rfl)))
  cases inc
  · exact ⟨.range (lit a i) (.sub (lit b j) (lit 1 default))⟩
  · exact ⟨.range (lit a i) (lit b j)⟩

theorem typedEval {a b : Int} {inc : Bool}
    (ha : Lex.fits a = true) (hb : Lex.fits b = true) (top : Lex.fits (lastValue b inc) = true)
    (i j depth δ ρ) : (typedTerm i j a b inc).evalIn depth δ ρ =
      .ok (.set (TypedTLA.makeRangeSet a (lastValue b inc))) := by
  have lit {z : Int} (fit : Lex.fits z = true) (p : Span) :
      (Flat.raw (.mk (.int z) p)).evalIn depth δ ρ = .ok (.int z) := by
    have bounds := of_decide_eq_true fit
    simp only [Flat.raw,Machine.Term.evalIn,Machine.Site.eval,Raw.observeRaw,
      Raw.literal,bounds] <;> rfl
  cases inc
  · change Lex.fits (b-1) = true at top
    have pred := of_decide_eq_true top
    have dec : (Machine.Term.sub (Flat.raw (.mk (.int b) j)) (.int 1)).evalIn
        depth δ ρ = .ok (.int (b-1)) := by
      rw [Machine.Term.evalIn,lit hb]
      change Raw.literal (b-1) = _
      simp [Raw.literal,pred]
    rw [typedTerm,Machine.Term.evalIn,lit ha]
    simp only [Bool.false_eq_true,ite_false,dec] <;> rfl
  · rw [typedTerm,Machine.Term.evalIn,lit ha]
    simp only [ite_true,lit hb] <;> rfl

theorem typedChoice {x : Ident} {p q r i j k sp} {a b : Int} {inc : Bool}
    (ha : Lex.fits a = true) (hb : Lex.fits b = true) (top : Lex.fits (lastValue b inc) = true)
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (step : Lex.extend env.vars ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: env.vars))
    (body : BoundBody cs ctx hs d (push l x.text none)
      (⟨x.text,x.span,.int⟩ :: env.vars) fuel source) :
    Walks cs ctx hs l env.vars (d+1) (max 2 fuel + 1)
      (.mk (.any [typedBinder x p q r i j k a b inc] source) sp) := by
  obtain ⟨code,hit,typed,go⟩ := body
  obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
  refine ⟨.over x.text (typedTerm i j a b inc) code,?_,?_,?_⟩
  · exact readIteration (typedIterations ha hb top valid ne _ _) hit
  · intro Γ scope
    obtain ⟨inner⟩ := typed (scope.under step (show shapeOf .int = some .int from rfl))
    obtain ⟨ev⟩ := typedEvidence (Γ := Γ) (Φ := Machine.Signatures.empty) (i := i) (j := j)
      (a := a) (b := b) (inc := inc)
    exact ⟨.over _ ev inner⟩
  · intro s ρ rel n enough depth
    obtain ⟨n,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
    have one (z : Int) := go (rel.enter step (.int z) (.range a (lastValue b inc)) (.inl rfl) []) (n+2) (by omega) depth
    have domain : SourceSem.domain (n+2) ctx s
        (.type (.mk (.range (.mk (.int a) i) (.mk (.int b) j) inc) r)) =
        .ok ((intervalValues a (lastValue b inc)).map SourceSem.Val.int) := by
      simp [SourceSem.domain,SourceSem.typeDomain,SourceSem.rangeDomain,sourceBounds ha hb top,
        SourceSem.ascending,intervalValues,SourceSem.Res.bind,Bind.bind,Pure.pure,Function.comp_def]
    have ty : SourceSem.ofType ctx (.mk (.range (.mk (.int a) i) (.mk (.int b) j) inc) r) =
        some (.range a (lastValue b inc)) := by
      simp [SourceSem.ofType,SourceSem.ofTypeAt,sourceBounds ha hb top]
    have target : (typedTerm i j a b inc).eval depth ρ = _ :=
      typedEval ha hb top i j depth (fun _ => none) ρ
    dsimp only
    rw [SourceSem.run,Machine.Step.run,target]
    simp only [typedBinder,SourceSem.bindersWith,SourceSem.binderParts,SourceSem.patternName,
      domain,SourceSem.domainTyWith,ty,intervalOrder]
    have bound := bindAll (intervalValues a (lastValue b inc)) s x.text (some (.range a (lastValue b inc)))
    simp only [bind,SourceSem.Res.bind,bound]
    cases source <;> exact runAll (intervalValues a (lastValue b inc)) one

end B1.V1.Actions.Rules
