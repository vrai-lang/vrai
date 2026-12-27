import RangeRule
import ScalarCompile

namespace B1.V1.Actions.Rules
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {bs : Lex.Names}
    {x : Ident} {p q r i j k m sp : Span} {e : Expr} {t : Machine.Term} {u : Size}

private def flags (a b : Bool) := if a = b then [a] else [false,true]

private theorem everyFlag {α : Type} (pack : α → TypedTLA.Val) (xs : List α)
    (src : α → SourceSem.Res SourceSem.Val)
    (dst : TypedTLA.Val → TypedTLA.EvalRes)
    (run : ∀ v, Related .flag (src v) (dst (pack v))) :
    Related .flag (SourceSem.allOf src xs)
      (Machine.every dst (xs.map pack)) := by
  induction xs with
  | nil => exact .ok (.flag true)
  | cons v vs ih =>
    have same := run v
    rw [SourceSem.allOf,List.map_cons,Machine.every]
    generalize src v = y, dst (pack v) = z at same ⊢
    cases same with
    | fault => exact .fault
    | ok value =>
      cases value with
      | flag f =>
        cases f
        · exact .ok (.flag false)
        · exact ih

private def invert : TypedTLA.EvalRes → TypedTLA.EvalRes
  | .ok (.bool b) => .ok (.bool (!b))
  | _ => .err

-- The producer uses not (all (not body)). A fault stays a fault at both negations.
private theorem someFlag {α : Type} (pack : α → TypedTLA.Val) (xs : List α)
    (src : α → SourceSem.Res SourceSem.Val)
    (dst : TypedTLA.Val → TypedTLA.EvalRes)
    (run : ∀ v, Related .flag (src v) (dst (pack v))) :
    Related .flag (SourceSem.anyOf src xs)
      (invert (Machine.every (fun v => invert (dst v)) (xs.map pack))) := by
  induction xs with
  | nil => exact .ok (.flag false)
  | cons v vs ih =>
    have same := run v
    rw [SourceSem.anyOf,List.map_cons,Machine.every]
    generalize src v = y, dst (pack v) = z at same ⊢
    cases same with
    | fault => exact .fault
    | ok value =>
      cases value with
      | flag f =>
        cases f
        · exact ih
        · exact .ok (.flag true)

private def quantTerm (ex : Bool) (x : String) (d body : Machine.Term) : Machine.Term :=
  if ex then .negate (.all x d (.negate body)) else .all x d body

private theorem quantResult {ex : Bool} {a b first second left right}
    (lo : Emitted (.method cs) ctx l bs a .flag first 254 none left)
    (hi : Emitted (.method cs) ctx l bs b .flag second 254 none right)
    (step : Lex.extend bs ⟨x.text,x.span,.flag⟩ = some (⟨x.text,x.span,.flag⟩ :: bs))
    (body : Emitted (.method cs) ctx (push l x.text none) (⟨x.text,x.span,.flag⟩ :: bs)
      e .flag u 255 (some .bool) t)
    (rel : Runtime (.method cs) bs ctx l s ρ) :
    Result (.method cs) bs ctx l s ρ
      (.mk (.quant (if ex then .exists_ else .all) [setBinder x p q r k [a,b]] (.mk [] e m)) sp)
      .flag (node [node [first,second],u]) (quantTerm ex x.text (.insert left (.singleton right)) t) := by
  constructor
  · intro n hn
    cases n with
    | zero => change 2 * (1 + _) ≤ 0 at hn; omega
    | succ => exact .flag
  · intro n hn; cases ex <;> rfl
  · cases ex <;> exact .inl rfl
  · intro Γ scope Φ
    obtain ⟨_,lowShape,low,_⟩ := lo.infer scope Φ
    obtain ⟨_,highShape,high,_⟩ := hi.infer scope Φ
    cases Option.some.inj lowShape
    cases Option.some.inj highShape
    obtain ⟨_,shape,ev,_⟩ := body.infer (scope.under step (show shapeOf .flag = some .bool from rfl)) Φ
    cases Option.some.inj shape
    cases ex
    · exact ⟨.bool,rfl,⟨.all _ (.insert low (.singleton high)) ev⟩⟩
    · exact ⟨.bool,rfl,⟨.negate (.all _ (.insert low (.singleton high)) (.negate ev))⟩⟩
  · intro xs n hn depth δ
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
    obtain ⟨n,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
    have ty : SourceSem.domainTyWith ctx (SourceSem.tyOf ctx (n+2) s.tys)
        (.in_ (.mk (.set [a,b]) r)) = some .bool := by
      have ka := (lo.uniform rel).known (n+1) (by omega)
      have kb := (hi.uniform rel).known (n+1) (by omega)
      simp only [SourceSem.domainTyWith,SourceSem.tyOf,List.map_cons,List.map_nil]
      generalize SourceSem.tyOf ctx (n+1) s.tys a = y at ka ⊢
      generalize SourceSem.tyOf ctx (n+1) s.tys b = z at kb ⊢
      cases ka; cases kb; rfl
    have run (v : Bool) := (body.uniform (rel.enter step (.flag v) .flag (.inl rfl) xs)).run
      [] (n+1) (by omega) depth δ
    let src := fun v => SourceSem.eval (n+1) ctx (s.bind x.text (.bool v) (some .bool)) e
    let dst := fun v => t.evalIn depth δ ((stage ρ xs).extend x.text v)
    have ca := (lo.uniform rel).run xs n (by omega) depth δ
    have cb := (hi.uniform rel).run xs n (by omega) depth δ
    cases ex <;>
      simp only [SourceSem.eval,SourceSem.support,setBinder,SourceSem.bindersWith,
        SourceSem.binderParts,SourceSem.patternName,SourceSem.domain,SourceSem.mapM',ty,
        quantTerm,Bool.false_eq_true,ite_false,ite_true,Machine.Term.evalIn] <;>
      generalize SourceSem.eval n ctx s a = sa, left.evalIn depth δ (stage ρ xs) = va at ca ⊢
    all_goals
      generalize SourceSem.eval n ctx s b = sb, right.evalIn depth δ (stage ρ xs) = vb at cb ⊢
      cases ca with
      | fault => exact .fault
      | ok v =>
        cases cb with
        | fault => exact .fault
        | ok w =>
          cases v with
          | flag i =>
            cases w with
            | flag j =>
              have all := everyFlag TypedTLA.Val.bool (flags i j) src dst run
              have anyOne := someFlag TypedTLA.Val.bool (flags i j) src dst run
              cases i <;> cases j <;> first | exact all | exact anyOne

private theorem visitQuant {items w vals ex}
    (valid : Machine.variableName l x.text = true) (ne : x.text.isEmpty = false)
    (safe : w ≠ some Machine.Shape.nat)
    (values : Machine.visit 255 l true (Flat.names bs) none (.mk (.set items) r) = some vals)
    (read : Machine.visit 255 (push l x.text none) true (x.text :: Flat.names bs)
      (some .bool) e = some t) :
    Machine.visit 256 l true (Flat.names bs) w
      (.mk (.quant (if ex then .exists_ else .all) [setBinder x p q r k items] (.mk [] e m)) sp) =
      some (quantTerm ex x.text vals t) := by
  have it : Machine.iterations (Machine.visit 255) l true (Flat.names bs)
      [setBinder x p q r k items] = some (push l x.text none,x.text :: Flat.names bs,
        [⟨x.text,vals,[]⟩]) := by
    have notEmpty : x.text ≠ "" := by intro eq; rw [eq] at ne; contradiction
    simp [setBinder,Machine.iterations,values,valid,notEmpty,Machine.distinct,guard,
      Machine.hint,Machine.element,push] <;> rfl
  have locals : Machine.localBindings (Machine.visit 255) (push l x.text none) true
      (x.text :: Flat.names bs) [] = some (push l x.text none,x.text :: Flat.names bs,[]) := by rfl
  cases ex <;> rw [Machine.visit] <;>
    simp only [beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,it,
      bind,Option.bind_some,locals,read] <;> rfl

private theorem singleQuant {ex : Bool} {item kind size term}
    (step : Lex.extend bs ⟨x.text,x.span,kind⟩ = some (⟨x.text,x.span,kind⟩ :: bs))
    (value : Emitted (.method cs) ctx l bs item kind size 254 none term)
    (body : Emitted (.method cs) ctx (push l x.text none) (⟨x.text,x.span,kind⟩ :: bs)
      e .flag u 255 (some .bool) t)
    (rel : Runtime (.method cs) bs ctx l s ρ) :
    Result (.method cs) bs ctx l s ρ
      (.mk (.quant (if ex then .exists_ else .all) [setBinder x p q r k [item]] (.mk [] e m)) sp)
      .flag (node [node [size],u]) (quantTerm ex x.text (.singleton term) t) := by
  constructor
  · intro n hn
    cases n with
    | zero => change 2 * (1 + _) ≤ 0 at hn; omega
    | succ => exact .flag
  · intro n hn; cases ex <;> rfl
  · cases ex <;> exact .inl rfl
  · intro Γ scope Φ
    obtain ⟨_,itemShape,ev,_⟩ := value.infer scope Φ
    obtain ⟨_,shape,test,_⟩ := body.infer (scope.under step itemShape) Φ
    cases Option.some.inj shape
    cases ex
    · exact ⟨.bool,rfl,⟨.all _ (.singleton ev) test⟩⟩
    · exact ⟨.bool,rfl,⟨.negate (.all _ (.singleton ev) (.negate test))⟩⟩
  · intro xs n hn depth δ
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
    obtain ⟨n,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
    have known := (value.uniform rel).known (n+1) (by omega)
    have ty : SourceSem.domainTyWith ctx (SourceSem.tyOf ctx (n+2) s.tys)
        (.in_ (.mk (.set [item]) r)) = SourceSem.tyOf ctx (n+1) s.tys item := by
      simp only [SourceSem.domainTyWith,SourceSem.tyOf,List.map_cons,List.map_nil]
      generalize SourceSem.tyOf ctx (n+1) s.tys item = y at known ⊢
      cases known <;> rfl
    have seen := (value.uniform rel).run xs n (by omega) depth δ
    cases ex <;>
      simp only [SourceSem.eval,SourceSem.support,setBinder,SourceSem.bindersWith,
        SourceSem.binderParts,SourceSem.patternName,SourceSem.domain,SourceSem.mapM',ty,
        quantTerm,Bool.false_eq_true,ite_false,ite_true,Machine.Term.evalIn] <;>
      generalize SourceSem.eval n ctx s item = y, term.evalIn depth δ (stage ρ xs) = z at seen ⊢
    all_goals
      cases seen with
      | fault => exact .fault
      | ok same =>
        have run := (body.uniform (rel.enter step same known (.inl rfl) xs)).run []
          (n+1) (by omega) depth δ
        have all := everyFlag TypedTLA.Val.bool [true] (fun _ => _) (fun _ => _) (fun _ => run)
        have anyOne := someFlag TypedTLA.Val.bool [true] (fun _ => _) (fun _ => _) (fun _ => run)
        cases same <;> first | exact all | exact anyOne

private theorem integerQuant {ex : Bool} {a b : Int} (ha : Lex.fits a = true) (hb : Lex.fits b = true)
    (step : Lex.extend bs ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: bs))
    (body : Emitted (.method cs) ctx (push l x.text none) (⟨x.text,x.span,.int⟩ :: bs)
      e .flag u 255 (some .bool) t)
    (rel : Runtime (.method cs) bs ctx l s ρ) :
    Result (.method cs) bs ctx l s ρ
      (.mk (.quant (if ex then .exists_ else .all)
        [setBinder x p q r k [.mk (.int a) i,.mk (.int b) j]] (.mk [] e m)) sp)
      .flag (node [Extension.pairSize,u]) (quantTerm ex x.text (Extension.pairTerm a b i j) t) := by
  constructor
  · intro n hn
    cases n with
    | zero => change 2 * (1 + _) ≤ 0 at hn; omega
    | succ => exact .flag
  · intro n hn; cases ex <;> rfl
  · cases ex <;> exact .inl rfl
  · intro Γ scope Φ
    obtain ⟨set⟩ := Extension.pairEvidence a b i j (Γ := Γ) (Φ := Φ)
    obtain ⟨_,shape,ev,_⟩ := body.infer (scope.under step (show shapeOf .int = some .int from rfl)) Φ
    cases Option.some.inj shape
    cases ex
    · exact ⟨.bool,rfl,⟨.all _ set ev⟩⟩
    · exact ⟨.bool,rfl,⟨.negate (.all _ set (.negate ev))⟩⟩
  · intro xs n hn depth δ
    simp only [Extension.pairSize,node,leaf,maxOf,List.map_cons,List.map_nil,List.foldr_cons,
      List.foldr_nil] at hn
    obtain ⟨n,rfl⟩ : ∃ j, n = j+4 := ⟨n-4,by omega⟩
    have run (v : Int) := (body.uniform (rel.enter step (.int v) .int (.inl rfl) xs)).run
      [] (n+2) (by omega) depth δ
    let src := fun v => SourceSem.eval (n+2) ctx (s.bind x.text (.int v) (some .int)) e
    let dst := fun v => t.evalIn depth δ ((stage ρ xs).extend x.text v)
    have all := everyFlag TypedTLA.Val.int (ordered a b) src dst run
    have anyOne := someFlag TypedTLA.Val.int (ordered a b) src dst run
    have domain : SourceSem.domain (n+3) ctx s
        (.in_ (.mk (.set [.mk (.int a) i,.mk (.int b) j]) r)) =
        .ok ((ordered a b).map SourceSem.Val.int) := by
      have vals := Extension.sourcePair ha hb (orderPair a b).1 ctx s n i j r
      unfold Extension.pair at vals
      rw [SourceSem.domain]
      simp only [vals]
      unfold ordered
      split <;> first | rfl | split <;> rfl
      intro lo hi inc span eq
      cases eq
    have machine := Extension.machinePair ha hb i j depth δ (stage ρ xs)
    cases ex <;> rw [SourceSem.eval] <;>
      simp only [setBinder,SourceSem.bindersWith,SourceSem.binderParts,SourceSem.patternName,
        domain,quantTerm,Bool.false_eq_true,ite_false,ite_true,Machine.Term.evalIn,machine,
        (orderPair a b).2]
    all_goals
      by_cases eq : a = b
      · simp only [ordered,ite_eq_left eq] at all anyOne ⊢
        first | exact all | exact anyOne
      by_cases lt : a < b
      · simp only [ordered,ite_eq_right eq,ite_eq_left lt] at all anyOne ⊢
        first | exact all | exact anyOne
      · simp only [ordered,ite_eq_right eq,ite_eq_right lt] at all anyOne ⊢
        first | exact all | exact anyOne

private theorem mappedTests {α β} (vs : List α) (f : β → SourceSem.Res SourceSem.Val)
    (g : α → β) :
    SourceSem.allOf f ((vs.map fun v => [g v]).flatten) = SourceSem.allOf (fun v => f (g v)) vs ∧
    SourceSem.anyOf f ((vs.map fun v => [g v]).flatten) = SourceSem.anyOf (fun v => f (g v)) vs := by
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    simp only [List.map_cons,List.flatten_cons,List.singleton_append,SourceSem.allOf,
      SourceSem.anyOf,ih.1,ih.2,and_self]

private theorem intervalQuant {ex : Bool} {a z : Int} {dom vals hint ty}
    (known : HasType .int (some ty)) (compatible : Hint .int hint)
    (domain : ∀ n, SourceSem.domain (n+3) ctx s dom =
      .ok ((intervalValues a z).map SourceSem.Val.int))
    (typed : ∀ n, SourceSem.domainTyWith ctx (SourceSem.tyOf ctx (n+3) s.tys) dom = some ty)
    (evidence : ∀ Γ Φ, Nonempty (Machine.ValueIn Φ Γ vals (.set .int)))
    (machine : ∀ depth δ env, Machine.Term.evalIn depth δ env vals =
      .ok (.set (TypedTLA.makeRangeSet a z)))
    (step : Lex.extend bs ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: bs))
    (body : Emitted (.method cs) ctx (push l x.text hint) (⟨x.text,x.span,.int⟩ :: bs)
      e .flag u 255 (some .bool) t)
    (rel : Runtime (.method cs) bs ctx l s ρ) :
    Result (.method cs) bs ctx l s ρ
      (.mk (.quant (if ex then .exists_ else .all)
        [.mk (.mk (.path ⟨[x],p⟩) q) dom k] (.mk [] e m)) sp)
      .flag (node [Extension.pairSize,u]) (quantTerm ex x.text vals t) := by
  constructor
  · intro n hn
    cases n with
    | zero => change 2 * (1 + _) ≤ 0 at hn; omega
    | succ => exact .flag
  · intro n hn; cases ex <;> rfl
  · cases ex <;> exact .inl rfl
  · intro Γ scope Φ
    obtain ⟨set⟩ := evidence Γ Φ
    obtain ⟨_,shape,ev,_⟩ := body.infer (scope.under step (show shapeOf .int = some .int from rfl)) Φ
    cases Option.some.inj shape
    cases ex
    · exact ⟨.bool,rfl,⟨.all _ set ev⟩⟩
    · exact ⟨.bool,rfl,⟨.negate (.all _ set (.negate ev))⟩⟩
  · intro xs n hn depth δ
    simp only [Extension.pairSize,node,leaf,maxOf,List.map_cons,List.map_nil,List.foldr_cons,
      List.foldr_nil] at hn
    obtain ⟨n,rfl⟩ : ∃ j, n = j+4 := ⟨n-4,by omega⟩
    have run (v : Int) := (body.uniform (rel.enter step (.int v) known compatible xs)).run
      [] (n+2) (by omega) depth δ
    let src := fun v => SourceSem.eval (n+2) ctx (s.bind x.text (.int v) (some ty)) e
    let dst := fun v => t.evalIn depth δ ((stage ρ xs).extend x.text v)
    let vs := intervalValues a z
    have all := everyFlag TypedTLA.Val.int vs src dst run
    have anyOne := someFlag TypedTLA.Val.int vs src dst run
    have bound := bindAll (intervalValues a z) s x.text (some ty)
    have mapped := mappedTests vs (fun env => SourceSem.evalBlock (n+3) ctx env (.mk [] e m))
      (fun v => s.bind x.text (.int v) (some ty))
    cases ex <;> rw [SourceSem.eval] <;>
      simp only [SourceSem.bindersWith,SourceSem.binderParts,SourceSem.patternName,
        domain,typed,quantTerm,Bool.false_eq_true,ite_false,ite_true,
        Machine.Term.evalIn,machine,intervalOrder,bind,SourceSem.Res.bind,bound]
    · change Related .flag (SourceSem.allOf _ _) _
      rw [mapped.1]
      exact all
    · change Related .flag (SourceSem.anyOf _ _) _
      rw [mapped.2]
      exact anyOne

private theorem rangeQuant {ex inc : Bool} {a b : Int} (ha : Lex.fits a = true) (hb : Lex.fits b = true)
    (step : Lex.extend bs ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: bs))
    (body : Emitted (.method cs) ctx (push l x.text (some .int)) (⟨x.text,x.span,.int⟩ :: bs)
      e .flag u 255 (some .bool) t)
    (rel : Runtime (.method cs) bs ctx l s ρ) :
    Result (.method cs) bs ctx l s ρ
      (.mk (.quant (if ex then .exists_ else .all)
        [rangeBinder x p q r i j k a b inc] (.mk [] e m)) sp)
      .flag (node [Extension.pairSize,u]) (quantTerm ex x.text (rangeTerm i j a b inc) t) := by
  refine intervalQuant .int (.inr rfl) ?_ (fun _ => rfl)
    (fun _ _ => intervalEvidence) (runInterval ha hb i j inc) step body rel
  intro n
  exact rangeDomain ha hb i j inc r (n+1)

private theorem typedQuant {ex inc : Bool} {a b : Int} (ha : Lex.fits a = true) (hb : Lex.fits b = true)
    (top : Lex.fits (lastValue b inc) = true)
    (step : Lex.extend bs ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: bs))
    (body : Emitted (.method cs) ctx (push l x.text none) (⟨x.text,x.span,.int⟩ :: bs)
      e .flag u 255 (some .bool) t)
    (rel : Runtime (.method cs) bs ctx l s ρ) :
    Result (.method cs) bs ctx l s ρ
      (.mk (.quant (if ex then .exists_ else .all)
        [typedBinder x p q r i j k a b inc] (.mk [] e m)) sp)
      .flag (node [Extension.pairSize,u]) (quantTerm ex x.text (typedTerm i j a b inc) t) := by
  refine intervalQuant (.range a (lastValue b inc)) (.inl rfl) ?_ ?_
    (fun _ _ => typedEvidence) (typedEval ha hb top i j) step body rel
  · intro n
    simp [SourceSem.domain,SourceSem.typeDomain,SourceSem.rangeDomain,sourceBounds ha hb top,
      SourceSem.ascending,intervalValues,SourceSem.Res.bind,Bind.bind,Pure.pure,Function.comp_def]
  · intro n
    simp [SourceSem.domainTyWith,SourceSem.ofType,SourceSem.ofTypeAt,sourceBounds ha hb top]

def quantified : Reads := fun env e => match e with
  | .mk (.quant quant [.mk (.mk (.path ⟨[x],_⟩) _)
      (.in_ (.mk (.set [.mk (.int a) _,.mk (.int b) _]) _)) _] (.mk [] body _)) _ => do
    guard (quant == .all || quant == .exists_)
    guard (Lex.fits a)
    guard (Lex.fits b)
    let bs ← Lex.extend env.vars ⟨x.text,x.span,.int⟩
    let (v,q) ← Extension.read {env with vars := bs} [] true 127 body
    guard (v.kind == .flag)
    guard (decide (q.height ≤ 255))
    return (⟨.flag,[]⟩,node [Extension.pairSize,q])
  | .mk (.quant quant [.mk (.mk (.path ⟨[x],_⟩) _)
      (.in_ (.mk (.set [a,b]) _)) _] (.mk [] body _)) _ => do
    guard (quant == .all || quant == .exists_)
    let (v₁,q₁) ← Extension.read env [] true 127 a
    let (v₂,q₂) ← Extension.read env [] true 127 b
    guard (v₁.kind == .flag)
    guard (v₂.kind == .flag)
    guard (decide (q₁.height ≤ 254))
    guard (decide (q₂.height ≤ 254))
    let bs ← Lex.extend env.vars ⟨x.text,x.span,.flag⟩
    let (v,q) ← Extension.read {env with vars := bs} [] true 127 body
    guard (v.kind == .flag)
    guard (decide (q.height ≤ 255))
    return (⟨.flag,[]⟩,node [node [q₁,q₂],q])
  | .mk (.quant quant [.mk (.mk (.path ⟨[x],_⟩) _)
      (.in_ (.mk (.range (.mk (.int a) _) (.mk (.int b) _) _) _)) _] (.mk [] body _)) _ => do
    guard (quant == .all || quant == .exists_)
    guard (Lex.fits a)
    guard (Lex.fits b)
    let bs ← Lex.extend env.vars ⟨x.text,x.span,.int⟩
    let (v,q) ← Extension.read {env with vars := bs} [] true 127 body
    guard (v.kind == .flag)
    guard (decide (q.height ≤ 255))
    return (⟨.flag,[]⟩,node [Extension.pairSize,q])
  | .mk (.quant quant [.mk (.mk (.path ⟨[x],_⟩) _)
      (.type (.mk (.range (.mk (.int a) _) (.mk (.int b) _) inc) _)) _] (.mk [] body _)) _ => do
    guard (quant == .all || quant == .exists_)
    guard (Lex.fits a)
    guard (Lex.fits b)
    guard (Lex.fits (lastValue b inc))
    let bs ← Lex.extend env.vars ⟨x.text,x.span,.int⟩
    let (v,q) ← Extension.read {env with vars := bs} [] true 127 body
    guard (v.kind == .flag)
    guard (decide (q.height ≤ 255))
    return (⟨.flag,[]⟩,node [Extension.pairSize,q])
  | .mk (.quant quant [.mk (.mk (.path ⟨[x],_⟩) _)
      (.in_ (.mk (.set [item]) _)) _] (.mk [] body _)) _ => do
    guard (quant == .all || quant == .exists_)
    let (value,size) ← Extension.read env [] true 127 item
    guard (decide (size.height ≤ 254))
    let bs ← Lex.extend env.vars ⟨x.text,x.span,value.kind⟩
    let (v,q) ← Extension.read {env with vars := bs} [] true 127 body
    guard (v.kind == .flag)
    guard (decide (q.height ≤ 255))
    return (⟨.flag,[]⟩,node [node [size],q])
  | _ => none

theorem quantifiedDirect {v} (hit : quantified env e = some (v,u)) : Direct l e := by
  unfold quantified at hit
  split at hit <;> first | contradiction | exact ⟨rfl,rfl,fun _ _ => rfl⟩

theorem quantifiedCompile {v} (fields : env.fields = cs.map Column.binder)
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (hit : quantified env e = some (v,u)) (w) (safe : w ≠ some Machine.Shape.nat) :
    ∃ t, Emitted (.method cs) ctx l env.vars e v.kind u 256 w t := by
  unfold quantified at hit
  split at hit <;> try contradiction
  next quant x p q a i b j r k e m sp =>
    simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,allowed,_,ha,_,hb,bs,step,⟨v,u⟩,lex,_,kind,_,room,eq⟩ := hit
    obtain ⟨ex,rfl⟩ : ∃ ex : Bool, quant = if ex then .exists_ else .all := by
      cases quant <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction
    cases eq
    cases (step_eq step).1
    obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
    have seed := h.enter step (.int 0) .int (.inl rfl) []
    obtain ⟨t,em⟩ := Extension.compile (mode := .method cs)
      (env := {env with vars := ⟨x.text,x.span,.int⟩ :: env.vars}) fields seed lex
      (of_decide_eq_true room) (w := some .bool) (by decide)
    rw [show v.kind = .flag from eq_of_beq kind] at em
    refine ⟨quantTerm ex x.text (Extension.pairTerm a b i j) t,?_,?_,?_⟩
    · exact visitQuant valid ne safe rfl em.read
    · exact fun scope Φ => (integerQuant (ex := ex) (p := p) (q := q) (r := r) (k := k)
        (m := m) (sp := sp) ha hb step em h).infer scope Φ
    · exact fun rel => integerQuant (ex := ex) ha hb step em rel

  next quant x p q a b r k e m sp _ =>
    simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,allowed,⟨v₁,q₁⟩,ha,⟨v₂,q₂⟩,hb,_,ka,_,kb,_,fa,_,fb,
      bs,step,⟨v,u⟩,lex,_,kind,_,room,eq⟩ := hit
    obtain ⟨ex,rfl⟩ : ∃ ex : Bool, quant = if ex then .exists_ else .all := by
      cases quant <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction
    cases eq
    cases (step_eq step).1
    obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
    obtain ⟨left,lo⟩ := Extension.compile (mode := .method cs) fields h ha
      (of_decide_eq_true fa) (w := none) (by decide)
    obtain ⟨right,hi⟩ := Extension.compile (mode := .method cs) fields h hb
      (of_decide_eq_true fb) (w := none) (by decide)
    rw [eq_of_beq ka] at lo
    rw [eq_of_beq kb] at hi
    have seed := h.enter step (.flag false) .flag (.inl rfl) []
    obtain ⟨t,em⟩ := Extension.compile (mode := .method cs)
      (env := {env with vars := ⟨x.text,x.span,.flag⟩ :: env.vars}) fields seed lex
      (of_decide_eq_true room) (w := some .bool) (by decide)
    rw [show v.kind = .flag from eq_of_beq kind] at em
    refine ⟨quantTerm ex x.text (.insert left (.singleton right)) t,?_,?_,?_⟩
    · refine visitQuant valid ne safe ?_ em.read
      have ra : Machine.visit 254 l true (Flat.names env.vars) none a = some left := lo.read
      have rb : Machine.visit 254 l true (Flat.names env.vars) none b = some right := hi.read
      rw [Machine.visit]
      simp [Machine.element,ra,rb,Machine.nonemptySet]
    · exact fun scope Φ => (quantResult (ex := ex) (p := p) (q := q) (r := r) (k := k)
        (m := m) (sp := sp) lo hi step em h).infer scope Φ
    · exact fun rel => quantResult (ex := ex) lo hi step em rel

  next quant x p q a i b j inc r k e m sp =>
    simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,allowed,_,ha,_,hb,bs,step,⟨v,u⟩,lex,_,kind,_,room,eq⟩ := hit
    obtain ⟨ex,rfl⟩ : ∃ ex : Bool, quant = if ex then .exists_ else .all := by
      cases quant <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction
    cases eq
    cases (step_eq step).1
    obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
    have seed := h.enter step (.int 0) .int (.inr rfl) []
    obtain ⟨t,em⟩ := Extension.compile (mode := .method cs)
      (env := {env with vars := ⟨x.text,x.span,.int⟩ :: env.vars}) fields seed lex
      (of_decide_eq_true room) (w := some .bool) (by decide)
    rw [show v.kind = .flag from eq_of_beq kind] at em
    refine ⟨quantTerm ex x.text (rangeTerm i j a b inc) t,?_,?_,?_⟩
    · have it : Machine.iterations (Machine.visit 255) l true (Flat.names env.vars)
          [rangeBinder x p q r i j k a b inc] = some (push l x.text (some .int),x.text :: Flat.names env.vars,
            [⟨x.text,rangeTerm i j a b inc,[]⟩]) := by
        have notEmpty : x.text ≠ "" := by intro eq; rw [eq] at ne; contradiction
        have values : Machine.visit 255 l true (Flat.names env.vars) none
            (.mk (.range (.mk (.int a) i) (.mk (.int b) j) inc) r) =
            some (rangeTerm i j a b inc) := by rfl
        cases inc <;> simp [rangeBinder,Machine.iterations,values,valid,notEmpty,Machine.distinct,guard,
          Machine.hint,Machine.element,push] <;> rfl
      have read : Machine.visit 255 (push l x.text (some .int)) true (x.text :: Flat.names env.vars)
          (some .bool) e = some t := em.read
      have locals : Machine.localBindings (Machine.visit 255) (push l x.text (some .int)) true
          (x.text :: Flat.names env.vars) [] =
          some (push l x.text (some .int),x.text :: Flat.names env.vars,[]) := by rfl
      unfold rangeBinder at it
      cases ex <;> rw [Machine.visit] <;>
        simp only [Mode.recv,beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,it,
          bind,Option.bind_some,locals,read] <;> rfl
    · exact fun scope Φ => (rangeQuant (inc := inc) (ex := ex) (p := p) (q := q) (r := r) (k := k)
        (m := m) (sp := sp) ha hb step em h).infer scope Φ
    · exact fun rel => rangeQuant (inc := inc) (ex := ex) ha hb step em rel

  next quant x p q a i b j inc r k e m sp =>
    simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,allowed,_,ha,_,hb,_,top,bs,step,⟨v,u⟩,lex,_,kind,_,room,eq⟩ := hit
    obtain ⟨ex,rfl⟩ : ∃ ex : Bool, quant = if ex then .exists_ else .all := by
      cases quant <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction
    cases eq
    cases (step_eq step).1
    obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
    have seed := h.enter step (.int 0) .int (.inl rfl) []
    obtain ⟨t,em⟩ := Extension.compile (mode := .method cs)
      (env := {env with vars := ⟨x.text,x.span,.int⟩ :: env.vars}) fields seed lex
      (of_decide_eq_true room) (w := some .bool) (by decide)
    rw [show v.kind = .flag from eq_of_beq kind] at em
    refine ⟨quantTerm ex x.text (typedTerm i j a b inc) t,?_,?_,?_⟩
    · have it := typedIterations (x := x) (p := p) (q := q) (r := r) (i := i) (j := j)
        (k := k) ha hb top valid ne (Machine.visit 255) (Flat.names env.vars)
      have read : Machine.visit 255 (push l x.text none) true (x.text :: Flat.names env.vars)
          (some .bool) e = some t := em.read
      have locals : Machine.localBindings (Machine.visit 255) (push l x.text none) true
          (x.text :: Flat.names env.vars) [] =
          some (push l x.text none,x.text :: Flat.names env.vars,[]) := by rfl
      unfold typedBinder at it
      cases ex <;> rw [Machine.visit] <;>
        simp only [Mode.recv,beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,it,
          bind,Option.bind_some,locals,read] <;> rfl
    · exact fun scope Φ => (typedQuant (inc := inc) (ex := ex) (p := p) (q := q) (r := r) (k := k)
        (m := m) (sp := sp) ha hb top step em h).infer scope Φ
    · exact fun rel => typedQuant (inc := inc) (ex := ex) ha hb top step em rel

  next quant x p q item r k e m sp =>
    simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,allowed,⟨value,size⟩,val,_,fits,bs,step,⟨v,u⟩,lex,_,kind,_,room,eq⟩ := hit
    obtain ⟨ex,rfl⟩ : ∃ ex : Bool, quant = if ex then .exists_ else .all := by
      cases quant <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction
    cases eq
    cases (step_eq step).1
    obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
    obtain ⟨term,em⟩ := Extension.compile (mode := .method cs) fields h val
      (of_decide_eq_true fits) (w := none) (by decide)
    obtain ⟨_,_,seed⟩ := h.seed step ((em.uniform h).known (2*size.expanded) (Nat.le_refl _)) (.inl rfl)
    obtain ⟨t,test⟩ := Extension.compile (mode := .method cs)
      (env := {env with vars := ⟨x.text,x.span,value.kind⟩ :: env.vars}) fields seed lex
      (of_decide_eq_true room) (w := some .bool) (by decide)
    rw [show v.kind = .flag from eq_of_beq kind] at test
    refine ⟨quantTerm ex x.text (.singleton term) t,?_,?_,?_⟩
    · refine visitQuant valid ne safe ?_ test.read
      have read : Machine.visit 254 l true (Flat.names env.vars) none item = some term := em.read
      rw [Machine.visit]
      simp [Machine.element,read,Machine.nonemptySet]
    · exact fun scope Φ => (singleQuant (ex := ex) (p := p) (q := q) (r := r) (k := k)
        (m := m) (sp := sp) step em test h).infer scope Φ
    · exact fun rel => singleQuant (ex := ex) step em test rel

end B1.V1.Actions.Rules
