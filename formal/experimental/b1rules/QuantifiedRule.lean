import RangeRule
import ScalarCompile

namespace B1.V1.Actions.Rules
open Surface F0029 Receiver Strict

variable {fuel : Nat} {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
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

private theorem quantResult {ex : Bool} {a b first second left right kind}
    (plain : kind = .int → Extension.plainInt a = true ∧ Extension.plainInt b = true)
    (lo : Emitted (.method cs) ctx l bs a kind first (fuel+1) none left)
    (hi : Emitted (.method cs) ctx l bs b kind second (fuel+1) none right)
    (step : Lex.extend bs ⟨x.text,x.span,kind⟩ = some (⟨x.text,x.span,kind⟩ :: bs))
    (body : Emitted (.method cs) ctx (push l x.text none) (⟨x.text,x.span,kind⟩ :: bs)
      e .flag u (fuel+2) (some .bool) t)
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
    cases Option.some.inj (lowShape.symm.trans highShape)
    obtain ⟨_,shape,ev,_⟩ := body.infer (scope.under step lowShape) Φ
    cases Option.some.inj shape
    cases ex
    · exact ⟨.bool,rfl,⟨.all _ (.insert low (.singleton high)) ev⟩⟩
    · exact ⟨.bool,rfl,⟨.negate (.all _ (.insert low (.singleton high)) (.negate ev))⟩⟩
  · intro xs n hn depth δ
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
    obtain ⟨n,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
    have ty : SourceSem.domainTyWith ctx (SourceSem.tyOf ctx (n+2) s.tys)
        (.in_ (.mk (.set [a,b]) r)) = some (if kind = .int then .int else .bool) := by
      have ka := (lo.uniform rel).known (n+1) (by omega)
      have kb := (hi.uniform rel).known (n+1) (by omega)
      simp only [SourceSem.domainTyWith,SourceSem.tyOf,List.map_cons,List.map_nil]
      cases kind with
      | int =>
        obtain ⟨pa,pb⟩ := plain rfl
        rw [Extension.intType pa ka,Extension.intType pb kb]
        rfl
      | record =>
        generalize SourceSem.tyOf ctx (n+1) s.tys a = y at ka
        cases ka
      | flag =>
        generalize SourceSem.tyOf ctx (n+1) s.tys a = y at ka ⊢
        generalize SourceSem.tyOf ctx (n+1) s.tys b = z at kb ⊢
        cases ka; cases kb; rfl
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
          | int i =>
            cases w with
            | int j =>
              have run (v : Int) := (body.uniform (rel.enter step (.int v) .int (.inl rfl) xs)).run
                [] (n+1) (by omega) depth δ
              let src := fun v => SourceSem.eval (n+1) ctx (s.bind x.text (.int v) (some .int)) e
              have all := everyFlag TypedTLA.Val.int (ordered i j) src dst run
              have anyOne := someFlag TypedTLA.Val.int (ordered i j) src dst run
              simp only [bind,SourceSem.Res.bind,pure,(orderPair i j).1,(orderPair i j).2]
              by_cases eq : i = j
              · simp only [ordered,ite_eq_left eq] at all anyOne ⊢
                first | exact all | exact anyOne
              by_cases lt : i < j
              · simp only [ordered,ite_eq_right eq,ite_eq_left lt] at all anyOne ⊢
                first | exact all | exact anyOne
              · simp only [ordered,ite_eq_right eq,ite_eq_right lt] at all anyOne ⊢
                first | exact all | exact anyOne
          | flag i =>
            have run (v : Bool) := (body.uniform (rel.enter step (.flag v) .flag (.inl rfl) xs)).run
              [] (n+1) (by omega) depth δ
            let src := fun v => SourceSem.eval (n+1) ctx (s.bind x.text (.bool v) (some .bool)) e
            cases w with
            | flag j =>
              have all := everyFlag TypedTLA.Val.bool (flags i j) src dst run
              have anyOne := someFlag TypedTLA.Val.bool (flags i j) src dst run
              cases i <;> cases j <;> first | exact all | exact anyOne

private theorem visitQuant {items w vals ex}
    (valid : Machine.variableName l x.text = true) (ne : x.text.isEmpty = false)
    (safe : w ≠ some Machine.Shape.nat)
    (values : Machine.visit (fuel+2) l true (Flat.names bs) none (.mk (.set items) r) = some vals)
    (read : Machine.visit (fuel+2) (push l x.text none) true (x.text :: Flat.names bs)
      (some .bool) e = some t) :
    Machine.visit (fuel+3) l true (Flat.names bs) w
      (.mk (.quant (if ex then .exists_ else .all) [setBinder x p q r k items] (.mk [] e m)) sp) =
      some (quantTerm ex x.text vals t) := by
  have it : Machine.iterations (Machine.visit (fuel+2)) l true (Flat.names bs)
      [setBinder x p q r k items] = some (push l x.text none,x.text :: Flat.names bs,
        [⟨x.text,vals,[]⟩]) := by
    have notEmpty : x.text ≠ "" := by intro eq; rw [eq] at ne; contradiction
    simp [setBinder,Machine.iterations,values,valid,notEmpty,Machine.distinct,guard,
      Machine.hint,Machine.element,push] <;> rfl
  have locals : Machine.localBindings (Machine.visit (fuel+2)) (push l x.text none) true
      (x.text :: Flat.names bs) [] = some (push l x.text none,x.text :: Flat.names bs,[]) := by rfl
  cases ex <;> rw [Machine.visit] <;>
    simp only [beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,it,
      bind,Option.bind_some,locals,read] <;> rfl

private theorem singleQuant {ex : Bool} {item kind size term}
    (step : Lex.extend bs ⟨x.text,x.span,kind⟩ = some (⟨x.text,x.span,kind⟩ :: bs))
    (value : Emitted (.method cs) ctx l bs item kind size (fuel+1) none term)
    (body : Emitted (.method cs) ctx (push l x.text none) (⟨x.text,x.span,kind⟩ :: bs)
      e .flag u (fuel+2) (some .bool) t)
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

private theorem mappedTests {α β} (vs : List α) (f : β → SourceSem.Res SourceSem.Val)
    (g : α → β) :
    SourceSem.allOf f ((vs.map fun v => [g v]).flatten) = SourceSem.allOf (fun v => f (g v)) vs ∧
    SourceSem.anyOf f ((vs.map fun v => [g v]).flatten) = SourceSem.anyOf (fun v => f (g v)) vs := by
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    simp only [List.map_cons,List.flatten_cons,List.singleton_append,SourceSem.allOf,
      SourceSem.anyOf,ih.1,ih.2,and_self]

private theorem intervalQuant {ex : Bool} {dom vals hint ty} {cost : Size}
    (known : HasType .int (some ty)) (compatible : Hint .int hint)
    (typed : ∀ n, SourceSem.domainTyWith ctx (SourceSem.tyOf ctx (n+1) s.tys) dom = some ty)
    (evidence : ∀ Γ, ContextOK (.method cs) bs Γ → ∀ Φ,
      Nonempty (Machine.ValueIn Φ Γ vals (.set .int)))
    (ends : ∀ xs n, 2 * cost.expanded ≤ n+2 → ∀ depth δ,
      (SourceSem.domain (n+1) ctx s dom = .fault ∧
        Machine.Term.evalIn depth δ (stage ρ xs) vals = .err) ∨
      ∃ a z, SourceSem.domain (n+1) ctx s dom =
        .ok ((intervalValues a z).map SourceSem.Val.int) ∧
        Machine.Term.evalIn depth δ (stage ρ xs) vals = .ok (.set (TypedTLA.makeRangeSet a z)))
    (step : Lex.extend bs ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: bs))
    (body : Emitted (.method cs) ctx (push l x.text hint) (⟨x.text,x.span,.int⟩ :: bs)
      e .flag u (fuel+2) (some .bool) t)
    (rel : Runtime (.method cs) bs ctx l s ρ) :
    Result (.method cs) bs ctx l s ρ
      (.mk (.quant (if ex then .exists_ else .all)
        [.mk (.mk (.path ⟨[x],p⟩) q) dom k] (.mk [] e m)) sp)
      .flag (node [cost,u]) (quantTerm ex x.text vals t) := by
  constructor
  · intro n hn
    cases n with
    | zero => change 2 * (1 + _) ≤ 0 at hn; omega
    | succ => exact .flag
  · intro n hn; cases ex <;> rfl
  · cases ex <;> exact .inl rfl
  · intro Γ scope Φ
    obtain ⟨set⟩ := evidence Γ scope Φ
    obtain ⟨_,shape,ev,_⟩ := body.infer (scope.under step (show shapeOf .int = some .int from rfl)) Φ
    cases Option.some.inj shape
    cases ex
    · exact ⟨.bool,rfl,⟨.all _ set ev⟩⟩
    · exact ⟨.bool,rfl,⟨.negate (.all _ set (.negate ev))⟩⟩
  · intro xs n hn depth δ
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
    obtain ⟨n,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    rcases ends xs n (by omega) depth δ with ⟨domain,machine⟩ | ⟨a,z,domain,machine⟩
    · cases ex <;> rw [SourceSem.eval] <;>
        simp only [SourceSem.bindersWith,SourceSem.binderParts,SourceSem.patternName,domain,
          quantTerm,Bool.false_eq_true,ite_false,ite_true,Machine.Term.evalIn,machine] <;> exact .fault
    have run (v : Int) := (body.uniform (rel.enter step (.int v) known compatible xs)).run
      [] n (by omega) depth δ
    let src := fun v => SourceSem.eval n ctx (s.bind x.text (.int v) (some ty)) e
    let dst := fun v => t.evalIn depth δ ((stage ρ xs).extend x.text v)
    let vs := intervalValues a z
    have all := everyFlag TypedTLA.Val.int vs src dst run
    have anyOne := someFlag TypedTLA.Val.int vs src dst run
    have bound := bindAll (intervalValues a z) s x.text (some ty)
    have mapped := mappedTests vs (fun env => SourceSem.evalBlock (n+1) ctx env (.mk [] e m))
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
      e .flag u (fuel+2) (some .bool) t)
    (rel : Runtime (.method cs) bs ctx l s ρ) :
    Result (.method cs) bs ctx l s ρ
      (.mk (.quant (if ex then .exists_ else .all)
        [rangeBinder x p q r i j k a b inc] (.mk [] e m)) sp)
      .flag (node [Extension.pairSize,u]) (quantTerm ex x.text (rangeTerm i j a b inc) t) := by
  refine intervalQuant .int (.inr rfl) (fun _ => rfl)
    (fun _ _ _ => intervalEvidence) ?_ step body rel
  intro xs n hn depth δ
  change 2 * 2 ≤ n+2 at hn
  obtain ⟨n,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  exact .inr ⟨a,lastValue b inc,rangeDomain ha hb i j inc r n,runInterval ha hb i j inc depth δ _⟩

private theorem typedQuant {ex inc : Bool} {a b : Int} (ha : Lex.fits a = true) (hb : Lex.fits b = true)
    (top : Lex.fits (lastValue b inc) = true)
    (step : Lex.extend bs ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: bs))
    (body : Emitted (.method cs) ctx (push l x.text none) (⟨x.text,x.span,.int⟩ :: bs)
      e .flag u (fuel+2) (some .bool) t)
    (rel : Runtime (.method cs) bs ctx l s ρ) :
    Result (.method cs) bs ctx l s ρ
      (.mk (.quant (if ex then .exists_ else .all)
        [typedBinder x p q r i j k a b inc] (.mk [] e m)) sp)
      .flag (node [Extension.pairSize,u]) (quantTerm ex x.text (typedTerm i j a b inc) t) := by
  refine intervalQuant (.range a (lastValue b inc)) (.inl rfl) ?_
    (fun _ _ _ => typedEvidence) ?_ step body rel
  · intro n
    simp [SourceSem.domainTyWith,SourceSem.ofType,SourceSem.ofTypeAt,sourceBounds ha hb top]
  · intro xs n _ depth δ
    refine .inr ⟨a,lastValue b inc,?_,typedEval ha hb top i j depth δ _⟩
    simp [SourceSem.domain,SourceSem.typeDomain,SourceSem.rangeDomain,sourceBounds ha hb top,
      SourceSem.ascending,intervalValues,SourceSem.Res.bind,Bind.bind,Pure.pure,Function.comp_def]

private theorem computedQuant {ex : Bool} {a b low high ta tb}
    (lo : Emitted (.method cs) ctx l bs a .int low (fuel+1) (some .int) ta)
    (hi : Emitted (.method cs) ctx l bs b .int high (fuel+1) (some .int) tb)
    (step : Lex.extend bs ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: bs))
    (body : Emitted (.method cs) ctx (push l x.text (some .int)) (⟨x.text,x.span,.int⟩ :: bs)
      e .flag u (fuel+2) (some .bool) t)
    (rel : Runtime (.method cs) bs ctx l s ρ) :
    Result (.method cs) bs ctx l s ρ
      (.mk (.quant (if ex then .exists_ else .all)
        [inclusiveBinder x p q r k a b] (.mk [] e m)) sp)
      .flag (node [node [low,high],u]) (quantTerm ex x.text (.range ta tb) t) := by
  refine intervalQuant .int (.inr rfl) (fun _ => rfl) ?_ ?_ step body rel
  · intro Γ scope Φ
    obtain ⟨_,hl,left,_⟩ := lo.infer scope Φ
    obtain ⟨_,hr,right,_⟩ := hi.infer scope Φ
    cases Option.some.inj hl
    cases Option.some.inj hr
    exact ⟨.range left right⟩
  · intro xs n hn depth δ
    simp only [node,maxOf,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil] at hn
    have left := (lo.uniform rel).run xs n (by omega) depth δ
    have right := (hi.uniform rel).run xs n (by omega) depth δ
    simp only [SourceSem.domain,Machine.Term.evalIn]
    generalize SourceSem.eval n ctx s a = sa, ta.evalIn depth δ (stage ρ xs) = va at left ⊢
    generalize SourceSem.eval n ctx s b = sb, tb.evalIn depth δ (stage ρ xs) = vb at right ⊢
    cases left with
    | fault => exact .inl ⟨rfl,rfl⟩
    | ok left =>
      cases left with
      | int i =>
        cases right with
        | fault => exact .inl ⟨rfl,rfl⟩
        | ok right =>
          cases right with
          | int j =>
            refine .inr ⟨i,j,?_,rfl⟩
            change SourceSem.Res.ok (SourceSem.ascending i j true) = _
            simp [SourceSem.ascending,intervalValues,Function.comp_def]

private def Compiles (cs : Columns) (ctx : SourceSem.Ctx) (l : Machine.Layout)
    (env : Lex.Env) (depth : Nat) (reader : Reads) : Prop :=
  ∀ {e v u}, reader env e = some (v,u) → ∀ w, w ≠ some Machine.Shape.nat →
    ∃ t, Emitted (.method cs) ctx l env.vars e v.kind u depth w t

-- A body is translated under the binder's extended environment.
private def UnderBinder (cs : Columns) (ctx : SourceSem.Ctx) (depth : Nat) (reader : Reads) :=
  ∀ {env : Lex.Env} {l s ρ}, env.fields = cs.map Column.binder →
    Runtime (.method cs) env.vars ctx l s ρ → Compiles cs ctx l env depth reader

def quantifiedAt (fuel : Nat) (test element : Reads) : Reads := fun env e => match e with
  | .mk (.quant quant [.mk (.mk (.path ⟨[x],_⟩) _)
      (.in_ (.mk (.set [a,b]) _)) _] (.mk [] body _)) _ => do
    guard (quant == .all || quant == .exists_)
    let (v₁,q₁) ← element env a
    let (v₂,q₂) ← element env b
    guard (v₁.kind == v₂.kind)
    guard (decide (v₁.kind = .int → Extension.plainInt a = true ∧ Extension.plainInt b = true))
    guard (decide (q₁.height ≤ (fuel+1)))
    guard (decide (q₂.height ≤ (fuel+1)))
    let bs ← Lex.extend env.vars ⟨x.text,x.span,v₁.kind⟩
    let (v,q) ← test {env with vars := bs} body
    guard (v.kind == .flag)
    guard (decide (q.height ≤ (fuel+2)))
    return (⟨.flag,[]⟩,node [node [q₁,q₂],q])
  | .mk (.quant quant [.mk (.mk (.path ⟨[x],_⟩) _)
      (.in_ (.mk (.range (.mk (.int a) _) (.mk (.int b) _) _) _)) _] (.mk [] body _)) _ => do
    guard (quant == .all || quant == .exists_)
    guard (Lex.fits a)
    guard (Lex.fits b)
    let bs ← Lex.extend env.vars ⟨x.text,x.span,.int⟩
    let (v,q) ← test {env with vars := bs} body
    guard (v.kind == .flag)
    guard (decide (q.height ≤ (fuel+2)))
    return (⟨.flag,[]⟩,node [Extension.pairSize,q])
  | .mk (.quant quant [.mk (.mk (.path ⟨[x],_⟩) _)
      (.in_ (.mk (.range a b true) _)) _] (.mk [] body _)) _ => do
    guard (quant == .all || quant == .exists_)
    let (v₁,q₁) ← element env a
    let (v₂,q₂) ← element env b
    guard (v₁.kind == .int)
    guard (v₂.kind == .int)
    guard (decide (q₁.height ≤ (fuel+1)))
    guard (decide (q₂.height ≤ (fuel+1)))
    let bs ← Lex.extend env.vars ⟨x.text,x.span,.int⟩
    let (v,q) ← test {env with vars := bs} body
    guard (v.kind == .flag)
    guard (decide (q.height ≤ (fuel+2)))
    return (⟨.flag,[]⟩,node [node [q₁,q₂],q])
  | .mk (.quant quant [.mk (.mk (.path ⟨[x],_⟩) _)
      (.type (.mk (.range (.mk (.int a) _) (.mk (.int b) _) inc) _)) _] (.mk [] body _)) _ => do
    guard (quant == .all || quant == .exists_)
    guard (Lex.fits a)
    guard (Lex.fits b)
    guard (Lex.fits (lastValue b inc))
    let bs ← Lex.extend env.vars ⟨x.text,x.span,.int⟩
    let (v,q) ← test {env with vars := bs} body
    guard (v.kind == .flag)
    guard (decide (q.height ≤ (fuel+2)))
    return (⟨.flag,[]⟩,node [Extension.pairSize,q])
  | .mk (.quant quant [.mk (.mk (.path ⟨[x],_⟩) _)
      (.in_ (.mk (.set [item]) _)) _] (.mk [] body _)) _ => do
    guard (quant == .all || quant == .exists_)
    let (value,size) ← element env item
    guard (decide (size.height ≤ (fuel+1)))
    let bs ← Lex.extend env.vars ⟨x.text,x.span,value.kind⟩
    let (v,q) ← test {env with vars := bs} body
    guard (v.kind == .flag)
    guard (decide (q.height ≤ (fuel+2)))
    return (⟨.flag,[]⟩,node [node [size],q])
  | _ => none

theorem quantifiedAtDirect {v test element} (hit : quantifiedAt fuel test element env e = some (v,u)) : Direct l e := by
  unfold quantifiedAt at hit
  split at hit <;> first | contradiction | exact ⟨rfl,rfl,fun _ _ => rfl⟩

private theorem quantifiedAtCompile {v test element} (body : UnderBinder cs ctx (fuel+2) test)
    (fields : env.fields = cs.map Column.binder)
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (domain : Compiles cs ctx l env (fuel+1) element)
    (hit : quantifiedAt fuel test element env e = some (v,u)) (w) (safe : w ≠ some Machine.Shape.nat) :
    ∃ t, Emitted (.method cs) ctx l env.vars e v.kind u (fuel+3) w t := by
  unfold quantifiedAt at hit
  split at hit <;> try contradiction
  next quant x p q a b r k e m sp =>
    simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,allowed,⟨v₁,q₁⟩,ha,⟨v₂,q₂⟩,hb,_,same,_,plain,_,_,_,_,
      bs,step,⟨v,u⟩,lex,_,kind,_,_,eq⟩ := hit
    obtain ⟨ex,rfl⟩ : ∃ ex : Bool, quant = if ex then .exists_ else .all := by
      cases quant <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction
    cases eq
    cases (step_eq step).1
    obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
    obtain ⟨left,lo⟩ := domain ha none (by decide)
    obtain ⟨right,hi⟩ := domain hb none (by decide)
    rw [← eq_of_beq same] at hi
    obtain ⟨_,_,seed⟩ := h.seed step ((lo.uniform h).known (2*q₁.expanded) (Nat.le_refl _)) (.inl rfl)
    obtain ⟨t,em⟩ := body
      (env := {env with vars := ⟨x.text,x.span,v₁.kind⟩ :: env.vars}) fields seed lex
      (some .bool) (by decide)
    rw [show v.kind = .flag from eq_of_beq kind] at em
    refine ⟨quantTerm ex x.text (.insert left (.singleton right)) t,?_,?_,?_⟩
    · refine visitQuant valid ne safe ?_ em.read
      have ra : Machine.visit (fuel+1) l true (Flat.names env.vars) none a = some left := lo.read
      have rb : Machine.visit (fuel+1) l true (Flat.names env.vars) none b = some right := hi.read
      rw [Machine.visit]
      simp [Machine.element,ra,rb,Machine.nonemptySet]
    · exact fun scope Φ => (quantResult (ex := ex) (p := p) (q := q) (r := r) (k := k)
        (m := m) (sp := sp) (of_decide_eq_true plain) lo hi step em h).infer scope Φ
    · exact fun rel => quantResult (ex := ex) (of_decide_eq_true plain) lo hi step em rel

  next quant x p q a i b j inc r k e m sp =>
    simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,allowed,_,ha,_,hb,bs,step,⟨v,u⟩,lex,_,kind,_,_,eq⟩ := hit
    obtain ⟨ex,rfl⟩ : ∃ ex : Bool, quant = if ex then .exists_ else .all := by
      cases quant <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction
    cases eq
    cases (step_eq step).1
    obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
    have seed := h.enter step (.int 0) .int (.inr rfl) []
    obtain ⟨t,em⟩ := body
      (env := {env with vars := ⟨x.text,x.span,.int⟩ :: env.vars}) fields seed lex
      (some .bool) (by decide)
    rw [show v.kind = .flag from eq_of_beq kind] at em
    refine ⟨quantTerm ex x.text (rangeTerm i j a b inc) t,?_,?_,?_⟩
    · have it : Machine.iterations (Machine.visit (fuel+2)) l true (Flat.names env.vars)
          [rangeBinder x p q r i j k a b inc] = some (push l x.text (some .int),x.text :: Flat.names env.vars,
            [⟨x.text,rangeTerm i j a b inc,[]⟩]) := by
        have notEmpty : x.text ≠ "" := by intro eq; rw [eq] at ne; contradiction
        have values : Machine.visit (fuel+2) l true (Flat.names env.vars) none
            (.mk (.range (.mk (.int a) i) (.mk (.int b) j) inc) r) =
            some (rangeTerm i j a b inc) := by rfl
        cases inc <;> simp [rangeBinder,Machine.iterations,values,valid,notEmpty,Machine.distinct,guard,
          Machine.hint,Machine.element,push] <;> rfl
      have read : Machine.visit (fuel+2) (push l x.text (some .int)) true (x.text :: Flat.names env.vars)
          (some .bool) e = some t := em.read
      have locals : Machine.localBindings (Machine.visit (fuel+2)) (push l x.text (some .int)) true
          (x.text :: Flat.names env.vars) [] =
          some (push l x.text (some .int),x.text :: Flat.names env.vars,[]) := by rfl
      unfold rangeBinder at it
      cases ex <;> rw [Machine.visit] <;>
        simp only [Mode.recv,beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,it,
          bind,Option.bind_some,locals,read] <;> rfl
    · exact fun scope Φ => (rangeQuant (inc := inc) (ex := ex) (p := p) (q := q) (r := r) (k := k)
        (m := m) (sp := sp) ha hb step em h).infer scope Φ
    · exact fun rel => rangeQuant (inc := inc) (ex := ex) ha hb step em rel

  next quant x p q a b r k e m sp _ =>
    simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,allowed,⟨v₁,q₁⟩,ha,⟨v₂,q₂⟩,hb,_,ka,_,kb,_,_,_,_,bs,step,⟨v,u⟩,lex,_,kind,_,_,eq⟩ := hit
    obtain ⟨ex,rfl⟩ : ∃ ex : Bool, quant = if ex then .exists_ else .all := by
      cases quant <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction
    cases eq
    cases (step_eq step).1
    obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
    obtain ⟨ta,lo⟩ := domain ha (some .int) (by decide)
    obtain ⟨tb,hi⟩ := domain hb (some .int) (by decide)
    rw [eq_of_beq ka] at lo
    rw [eq_of_beq kb] at hi
    have seed := h.enter step (.int 0) .int (.inr rfl) []
    obtain ⟨t,em⟩ := body
      (env := {env with vars := ⟨x.text,x.span,.int⟩ :: env.vars}) fields seed lex
      (some .bool) (by decide)
    rw [show v.kind = .flag from eq_of_beq kind] at em
    refine ⟨quantTerm ex x.text (.range ta tb) t,?_,?_,?_⟩
    · have it : Machine.iterations (Machine.visit (fuel+2)) l true (Flat.names env.vars)
          [inclusiveBinder x p q r k a b] = some (push l x.text (some .int),x.text :: Flat.names env.vars,
            [⟨x.text,.range ta tb,[]⟩]) := by
        have notEmpty : x.text ≠ "" := by intro eq; rw [eq] at ne; contradiction
        have values : Machine.visit (fuel+2) l true (Flat.names env.vars) none
            (.mk (.range a b true) r) =
            some (.range ta tb) := by
          have left : Machine.visit (fuel+1) l true (Flat.names env.vars) (some .int) a = some ta := lo.read
          have right : Machine.visit (fuel+1) l true (Flat.names env.vars) (some .int) b = some tb := hi.read
          rw [Machine.visit]
          simp [left,right,Machine.interval]
        simp [inclusiveBinder,Machine.iterations,values,valid,notEmpty,Machine.distinct,guard,
          Machine.hint,Machine.element,push] <;> rfl
      have read : Machine.visit (fuel+2) (push l x.text (some .int)) true (x.text :: Flat.names env.vars)
          (some .bool) e = some t := em.read
      have locals : Machine.localBindings (Machine.visit (fuel+2)) (push l x.text (some .int)) true
          (x.text :: Flat.names env.vars) [] =
          some (push l x.text (some .int),x.text :: Flat.names env.vars,[]) := by rfl
      unfold inclusiveBinder at it
      cases ex <;> rw [Machine.visit] <;>
        simp only [Mode.recv,beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,it,
          bind,Option.bind_some,locals,read] <;> rfl
    · exact fun scope Φ => (computedQuant (ex := ex) (p := p) (q := q) (r := r) (k := k)
        (m := m) (sp := sp) lo hi step em h).infer scope Φ
    · exact fun rel => computedQuant (ex := ex) lo hi step em rel

  next quant x p q a i b j inc r k e m sp =>
    simp only [bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨_,allowed,_,ha,_,hb,_,top,bs,step,⟨v,u⟩,lex,_,kind,_,_,eq⟩ := hit
    obtain ⟨ex,rfl⟩ : ∃ ex : Bool, quant = if ex then .exists_ else .all := by
      cases quant <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction
    cases eq
    cases (step_eq step).1
    obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
    have seed := h.enter step (.int 0) .int (.inl rfl) []
    obtain ⟨t,em⟩ := body
      (env := {env with vars := ⟨x.text,x.span,.int⟩ :: env.vars}) fields seed lex
      (some .bool) (by decide)
    rw [show v.kind = .flag from eq_of_beq kind] at em
    refine ⟨quantTerm ex x.text (typedTerm i j a b inc) t,?_,?_,?_⟩
    · have it := typedIterations (x := x) (p := p) (q := q) (r := r) (i := i) (j := j)
        (k := k) ha hb top valid ne (Machine.visit (fuel+2)) (Flat.names env.vars)
      have read : Machine.visit (fuel+2) (push l x.text none) true (x.text :: Flat.names env.vars)
          (some .bool) e = some t := em.read
      have locals : Machine.localBindings (Machine.visit (fuel+2)) (push l x.text none) true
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
    obtain ⟨_,allowed,⟨value,size⟩,val,_,_,bs,step,⟨v,u⟩,lex,_,kind,_,_,eq⟩ := hit
    obtain ⟨ex,rfl⟩ : ∃ ex : Bool, quant = if ex then .exists_ else .all := by
      cases quant <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction
    cases eq
    cases (step_eq step).1
    obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
    obtain ⟨term,em⟩ := domain val none (by decide)
    obtain ⟨_,_,seed⟩ := h.seed step ((em.uniform h).known (2*size.expanded) (Nat.le_refl _)) (.inl rfl)
    obtain ⟨t,test⟩ := body
      (env := {env with vars := ⟨x.text,x.span,value.kind⟩ :: env.vars}) fields seed lex
      (some .bool) (by decide)
    rw [show v.kind = .flag from eq_of_beq kind] at test
    refine ⟨quantTerm ex x.text (.singleton term) t,?_,?_,?_⟩
    · refine visitQuant valid ne safe ?_ test.read
      have read : Machine.visit (fuel+1) l true (Flat.names env.vars) none item = some term := em.read
      rw [Machine.visit]
      simp [Machine.element,read,Machine.nonemptySet]
    · exact fun scope Φ => (singleQuant (ex := ex) (p := p) (q := q) (r := r) (k := k)
        (m := m) (sp := sp) step em test h).infer scope Φ
    · exact fun rel => singleQuant (ex := ex) step em test rel

private def scalarAt (depth : Nat) : Reads := fun env e => do
  let (v,q) ← Extension.read env [] true 127 e
  guard (decide (q.height ≤ depth))
  return (v,q)

/-- A child can be a quantifier or a scalar, with one visit spent on the parent. -/
private def operand (depth : Nat) (child : Reads) : Reads := fun env e =>
  (child env e).or (scalarAt depth env e)

private theorem scalarAtCompile {depth} (fields : env.fields = cs.map Column.binder)
    (h : Runtime (.method cs) env.vars ctx l s ρ) :
    Compiles cs ctx l env depth (scalarAt depth) := by
  intro e v u hit w safe
  simp only [scalarAt,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,Option.some.injEq] at hit
  obtain ⟨⟨_,_⟩,lex,_,room,eq⟩ := hit
  cases eq
  exact Extension.compile (mode := .method cs) fields h lex (of_decide_eq_true room) safe

private theorem operandCompile {depth child} (fields : env.fields = cs.map Column.binder)
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (ih : Compiles cs ctx l env depth child) :
    Compiles cs ctx l env depth (operand depth child) := by
  intro e v u hit w safe
  rcases Option.or_eq_some_iff.mp hit with quant | ⟨_,scalar⟩
  · exact ih quant w safe
  · exact scalarAtCompile fields h scalar w safe

private theorem siblingSafe (l e) : Machine.operandHint l e ≠ some Machine.Shape.nat := by
  unfold Machine.operandHint
  split <;> first | decide | assumption

theorem branchDirect {g a b p q r sp} (arm : Direct l a) :
    Direct l (Flat.branch g a b p q r sp) := by
  have scalar : Machine.localRecord l (Flat.branch g a b p q r sp) = false := by
    rw [Flat.branch,Machine.localRecord,arm.1] <;> rfl
  refine ⟨scalar,rfl,?_⟩
  intro recv xs
  unfold Flat.branch at *
  rw [Machine.actionValue,scalar] <;> rfl

-- The source infers a conditional from the first arm unless it needs
-- contextual typing. Check only the shape used for that decision.
private def independent : Expr → Bool
  | .mk (.if_ _ (.mk [] a _) (some (.mk (.block (.mk [] _ _)) _))) _ => independent a
  | .mk (.int _) _ | .mk (.bool _) _ | .mk (.path ⟨[_],_⟩) _
  | .mk (.field (.mk .selfValue _) _) _ | .mk (.quant ..) _
  | .mk (.binary ..) _ | .mk (.unary ..) _ => true
  | _ => false

private theorem independentArm (ok : independent e = true) :
    Direct l e ∧ ∀ i, SourceSem.needsContext i e = false := by
  induction e using independent.induct
  · rename_i ih
    rw [independent] at ok
    obtain ⟨direct,closed⟩ := ih ok
    refine ⟨branchDirect direct,?_⟩
    intro i
    cases i with
    | zero => rfl
    | succ n => simp [SourceSem.needsContext,closed n]
  all_goals first
    | exact ⟨⟨rfl,rfl,fun _ _ => rfl⟩,fun i => by cases i <;> rfl⟩
    | exfalso
      unfold independent at ok
      split at ok <;> first | contradiction | solve_by_elim

private def layer (n : Nat) (child item : Reads) : Reads := fun env e =>
  let arg := operand (n+3) child env
  match e with
  | .mk (.if_ g (.mk [] a _) (some (.mk (.block (.mk [] b _)) _))) _ => do
    guard (Extension.computed g || Extension.computed a || Extension.computed b)
    guard (independent a)
    Extension.conditional (arg g) (arg a) (arg b)
  | .mk (.unary .not a) _ => Extension.negate (arg a)
  | .mk (.binary .in_ a (.mk (.set [b]) _)) _ =>
    Extension.singleMembership (arg a) (operand (n+2) item env b)
  | .mk (.binary .in_ a (.mk (.set [b,c]) _)) _ =>
    Extension.membership b c (arg a)
      (operand (n+2) item env b) (operand (n+2) item env c)
  | .mk (.binary .sub a b) _ => Extension.binary .int .int (arg a) (arg b)
  | .mk (.binary .ne a b) _ => Extension.equality (arg a) (arg b)
  | .mk (.binary .eq a b) _ => Extension.equality (arg a) (arg b)
  | .mk (.binary .lt a b) _ => Extension.binary .int .flag (arg a) (arg b)
  | .mk (.binary .gt a b) _ => Extension.binary .int .flag (arg a) (arg b)
  | .mk (.binary .ge a b) _ => Extension.binary .int .flag (arg a) (arg b)
  | .mk (.binary .le a b) _ => Extension.binary .int .flag (arg a) (arg b)
  | .mk (.binary .div a b) _ => Extension.binary .int .int (arg a) (arg b)
  | .mk (.binary .rem a b) _ => Extension.binary .int .int (arg a) (arg b)
  | .mk (.binary .add a b) _ => Extension.binary .int .int (arg a) (arg b)
  | .mk (.binary .mul a b) _ => Extension.binary .int .int (arg a) (arg b)
  | .mk (.binary .or a b) _ => Extension.binary .flag .flag (arg a) (arg b)
  | .mk (.binary .and a b) _ => Extension.binary .flag .flag (arg a) (arg b)
  | .mk (.binary .implies a b) _ => Extension.binary .flag .flag (arg a) (arg b)
  | _ => quantifiedAt (n+1) (operand (n+3) child) (operand (n+2) item) env e

/-- Each connective spends one producer visit. The final three suffice for a
    quantifier with a singleton domain and an atomic predicate. -/
private def nested : Nat → Reads × Reads
  | 0 => (quantifiedAt 0 (scalarAt 2) (scalarAt 1),fun _ _ => none)
  | n+1 =>
    -- Set elements spend a second visit on the set constructor.
    let prev := nested n
    (layer n prev.1 prev.2,prev.1)

def quantified := (nested 253).1

theorem quantifiedDirect {v}
    (hit : quantified env e = some (v,u)) : Direct l e := by
  change layer 252 (nested 252).1 (nested 252).2 env e = _ at hit
  unfold layer at hit
  dsimp only at hit
  split at hit <;> try exact ⟨rfl,rfl,fun _ _ => rfl⟩
  · simp only [bind,Option.bind_eq_some_iff,guard_ok] at hit
    obtain ⟨_,_,_,ok,_⟩ := hit
    exact branchDirect (independentArm ok).1
  · exact quantifiedAtDirect hit

private theorem subtractCompile {a b v n w}
    (fields : env.fields = cs.map Column.binder) (h : Runtime (.method cs) env.vars ctx l s ρ)
    (ih : Compiles cs ctx l env (n+3) (nested n).1)
    (hit : Extension.binary .int .int (operand (n+3) (nested n).1 env a)
      (operand (n+3) (nested n).1 env b) = some (v,u)) (safe : w ≠ some Machine.Shape.nat) :
    ∃ t, Emitted (.method cs) ctx l env.vars (.mk (.binary .sub a b) sp) v.kind u (n+4) w t := by
  simp only [Extension.binary,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨⟨x,q⟩,hx,⟨y,r⟩,hy,_,kx,_,ky,eq⟩ := hit
  cases eq
  obtain ⟨ta,pa⟩ := operandCompile fields h ih hx _ (siblingSafe l b)
  obtain ⟨tb,pb⟩ := operandCompile fields h ih hy _ (siblingSafe l a)
  rw [eq_of_beq kx] at pa
  rw [eq_of_beq ky] at pb
  refine ⟨.sub ta tb,Extension.visitSub safe pa.read pb.read (pa.uniform h).hint ?_,
    fun scope Φ => ((pa.uniform h).sub (pb.uniform h) sp).infer scope Φ,
    fun rel => (pa.uniform rel).sub (pb.uniform rel) sp⟩
  intro ys p eq
  subst b
  cases n <;> contradiction

private theorem equalCompile (neg : Bool) {a b v n w}
    (fields : env.fields = cs.map Column.binder) (h : Runtime (.method cs) env.vars ctx l s ρ)
    (ih : Compiles cs ctx l env (n+3) (nested n).1)
    (hit : Extension.equality (operand (n+3) (nested n).1 env a)
      (operand (n+3) (nested n).1 env b) = some (v,u)) (safe : w ≠ some Machine.Shape.nat) :
    ∃ t, Emitted (.method cs) ctx l env.vars
      (.mk (.binary (if neg then .ne else .eq) a b) sp) v.kind u (n+4) w t := by
  simp only [Extension.equality,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
    Option.some.injEq] at hit
  obtain ⟨⟨x,q⟩,hx,⟨y,z⟩,hy,_,kind,eq⟩ := hit
  cases eq
  obtain ⟨ta,pa⟩ := operandCompile fields h ih hx _ (siblingSafe l b)
  obtain ⟨tb,pb⟩ := operandCompile fields h ih hy _ (siblingSafe l a)
  rw [← eq_of_beq kind] at pb
  cases neg <;> first
  | refine ⟨.negate (.eq ta tb),?_,
    fun scope Φ => ((Extension.equalityResult (sp := sp) (pa.uniform h) (pb.uniform h)).2).infer scope Φ,
    fun rel => (Extension.equalityResult (pa.uniform rel) (pb.uniform rel)).2⟩
  | refine ⟨.eq ta tb,?_,
    fun scope Φ => ((Extension.equalityResult (sp := sp) (pa.uniform h) (pb.uniform h)).1).infer scope Φ,
    fun rel => (Extension.equalityResult (pa.uniform rel) (pb.uniform rel)).1⟩
  all_goals
    have ra := pa.read
    have rb := pb.read
    rw [Machine.visit]
    simp only [beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,ite_true,ra,rb] <;> rfl

private theorem nestedCompile (fields : env.fields = cs.map Column.binder)
    (h : Runtime (.method cs) env.vars ctx l s ρ) (n : Nat) :
    Compiles cs ctx l env (n+3) (nested n).1 ∧ Compiles cs ctx l env (n+2) (nested n).2 := by
  induction n generalizing env l s ρ with
  | zero =>
    have base : UnderBinder cs ctx 2 (scalarAt 2) := fun f r => scalarAtCompile f r
    refine ⟨fun hit w safe => quantifiedAtCompile base fields h (scalarAtCompile fields h) hit w safe,?_⟩
    intro e v u hit
    contradiction
  | succ n both =>
    have body : UnderBinder cs ctx (n+3) (operand (n+3) (nested n).1) :=
      fun f r => operandCompile f r (both f r).1
    obtain ⟨ih,item⟩ := both fields h
    refine ⟨?_,ih⟩
    intro e v u hit w safe
    change layer n (nested n).1 (nested n).2 env e = _ at hit
    unfold layer at hit
    dsimp only at hit
    split at hit
    next g a p b q r sp =>
      simp only [Extension.conditional,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
        Option.some.injEq] at hit
      obtain ⟨_,sep,_,ok,⟨guarded,c⟩,hg,_,kg,⟨x,size⟩,hx,⟨y,z⟩,hy,_,kind,eq⟩ := hit
      have closed := (independentArm (l := l) ok).2
      cases eq
      obtain ⟨tg,pg⟩ := operandCompile fields h ih hg none (by decide)
      obtain ⟨ta,pa⟩ := operandCompile fields h ih hx w safe
      obtain ⟨tb,pb⟩ := operandCompile fields h ih hy w safe
      rw [eq_of_beq kg] at pg
      rw [← eq_of_beq kind] at pb
      refine ⟨.select tg ta tb,?_,
        fun scope Φ => (Extension.conditionalResult (sp := sp) (p := p) (q := q) (r := r)
          (pg.uniform h) (pa.uniform h) (pb.uniform h) closed).infer scope Φ,
        fun rel => Extension.conditionalResult (pg.uniform rel) (pa.uniform rel) (pb.uniform rel) closed⟩
      erw [Flat.branch_read safe pg.read pa.read pb.read]
      simp [Flat.useInline,Extension.separate l _ sep]
    next a sp =>
      simp only [Extension.negate,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
        Option.some.injEq] at hit
      obtain ⟨⟨x,q⟩,hx,_,kind,eq⟩ := hit
      cases eq
      obtain ⟨t,em⟩ := operandCompile fields h ih hx none (by decide)
      rw [eq_of_beq kind] at em ⊢
      refine ⟨.negate t,?_,
        fun scope Φ => (Extension.negateResult (sp := sp) (em.uniform h)).infer scope Φ,
        fun rel => Extension.negateResult (em.uniform rel)⟩
      have read : Machine.visit (n+3) l true (Flat.names env.vars) none a = some t := em.read
      rw [Machine.visit]
      simp only [Mode.recv,beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,read] <;> rfl
    next a b r sp =>
      simp only [Extension.singleMembership,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
        Option.some.injEq] at hit
      obtain ⟨⟨x,q⟩,hx,⟨y,z⟩,hy,_,kind,eq⟩ := hit
      cases eq
      obtain ⟨ta,pa⟩ := operandCompile fields h ih hx none (by decide)
      obtain ⟨tb,pb⟩ := operandCompile fields h item hy none (by decide)
      rw [← eq_of_beq kind] at pb
      refine ⟨.member ta (.singleton tb),?_,
        fun scope Φ => (Extension.singleResult (sp := sp) (r := r)
          (pa.uniform h) (pb.uniform h)).infer scope Φ,
        fun rel => Extension.singleResult (pa.uniform rel) (pb.uniform rel)⟩
      exact Extension.visitSingle safe (pa.uniform h).hint pa.read pb.read
    next a b c r sp =>
      simp only [Extension.membership,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
        Option.some.injEq] at hit
      obtain ⟨⟨x,q⟩,hx,⟨y,v⟩,hy,⟨z,o⟩,hz,_,ky,_,kz,_,plain,eq⟩ := hit
      cases eq
      obtain ⟨ta,pa⟩ := operandCompile fields h ih hx none (by decide)
      obtain ⟨tb,pb⟩ := operandCompile fields h item hy none (by decide)
      obtain ⟨tc,pc⟩ := operandCompile fields h item hz none (by decide)
      rw [← eq_of_beq ky] at pb
      rw [← eq_of_beq kz] at pc
      refine ⟨.member ta (.insert tb (.singleton tc)),?_,
        fun scope Φ => (Extension.memberResult (sp := sp) (r := r) (pa.uniform h)
          (pb.uniform h) (pc.uniform h) (of_decide_eq_true plain)).infer scope Φ,
        fun rel => Extension.memberResult (pa.uniform rel) (pb.uniform rel) (pc.uniform rel)
          (of_decide_eq_true plain)⟩
      exact Extension.visitMember safe (pa.uniform h).hint pa.read pb.read pc.read
    · exact subtractCompile fields h ih hit safe
    · exact equalCompile true fields h ih hit safe
    · exact equalCompile false fields h ih hit safe
    -- Strict less-than requests integers for both operands.
    next a b sp =>
      simp only [Extension.binary,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
        Option.some.injEq] at hit
      obtain ⟨⟨x,q⟩,hx,⟨y,r⟩,hy,_,kx,_,ky,eq⟩ := hit
      cases eq
      obtain ⟨ta,pa⟩ := operandCompile fields h ih hx (some .int) (by decide)
      obtain ⟨tb,pb⟩ := operandCompile fields h ih hy (some .int) (by decide)
      rw [eq_of_beq kx] at pa
      rw [eq_of_beq ky] at pb
      refine ⟨.lt ta tb,?_,
        fun scope Φ => (Extension.comparisonResult (sp := sp) .lt
          (pa.uniform h) (pb.uniform h)).infer scope Φ,
        fun rel => Extension.comparisonResult .lt (pa.uniform rel) (pb.uniform rel)⟩
      have ra := pa.read
      have rb := pb.read
      rw [Machine.visit]
      simp only [beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,ra,rb] <;> rfl
    all_goals try exact quantifiedAtCompile body fields h (operandCompile fields h item) hit w safe
    all_goals
      rename_i a b sp
      simp only [Extension.binary,bind,Option.bind_eq_some_iff,guard_ok,Option.pure_def,
        Option.some.injEq] at hit
      obtain ⟨⟨x,q⟩,hx,⟨y,r⟩,hy,_,kx,_,ky,eq⟩ := hit
      cases eq
      obtain ⟨ta,pa⟩ := operandCompile fields h ih hx _ (siblingSafe l b)
      obtain ⟨tb,pb⟩ := operandCompile fields h ih hy _ (siblingSafe l a)
      rw [eq_of_beq kx] at pa
      rw [eq_of_beq ky] at pb
      first
      | refine ⟨.lt tb ta,?_,
        fun scope Φ => (Extension.comparisonResult (sp := sp) .gt
          (pa.uniform h) (pb.uniform h)).infer scope Φ,
        fun rel => Extension.comparisonResult .gt (pa.uniform rel) (pb.uniform rel)⟩
      | refine ⟨.negate (.lt ta tb),?_,
        fun scope Φ => (Extension.comparisonResult (sp := sp) .ge
          (pa.uniform h) (pb.uniform h)).infer scope Φ,
        fun rel => Extension.comparisonResult .ge (pa.uniform rel) (pb.uniform rel)⟩
      | refine ⟨.negate (.lt tb ta),?_,
        fun scope Φ => (Extension.comparisonResult (sp := sp) .le
          (pa.uniform h) (pb.uniform h)).infer scope Φ,
        fun rel => Extension.comparisonResult .le (pa.uniform rel) (pb.uniform rel)⟩
      | refine ⟨.quot ta tb,?_,
        fun scope Φ => (Extension.arithmeticResult (sp := sp) .div
          (pa.uniform h) (pb.uniform h)).infer scope Φ,
        fun rel => Extension.arithmeticResult .div (pa.uniform rel) (pb.uniform rel)⟩
      | refine ⟨.rem ta tb,?_,
        fun scope Φ => (Extension.arithmeticResult (sp := sp) .rem
          (pa.uniform h) (pb.uniform h)).infer scope Φ,
        fun rel => Extension.arithmeticResult .rem (pa.uniform rel) (pb.uniform rel)⟩
      | refine ⟨.add ta tb,?_,
        fun scope Φ => ((pa.uniform h).add (pb.uniform h) sp).infer scope Φ,
        fun rel => (pa.uniform rel).add (pb.uniform rel) sp⟩
      | refine ⟨.times ta tb,?_,
        fun scope Φ => (Extension.arithmeticResult (sp := sp) .mul
          (pa.uniform h) (pb.uniform h)).infer scope Φ,
        fun rel => Extension.arithmeticResult .mul (pa.uniform rel) (pb.uniform rel)⟩
      | refine ⟨.disj ta tb,?_,
        fun scope Φ => (Extension.shortCircuitResult (sp := sp) .or
          (pa.uniform h) (pb.uniform h)).infer scope Φ,
        fun rel => Extension.shortCircuitResult .or (pa.uniform rel) (pb.uniform rel)⟩
      | refine ⟨.conj ta tb,?_,
        fun scope Φ => (Extension.shortCircuitResult (sp := sp) .and
          (pa.uniform h) (pb.uniform h)).infer scope Φ,
        fun rel => Extension.shortCircuitResult .and (pa.uniform rel) (pb.uniform rel)⟩
      | refine ⟨.implies ta tb,?_,
        fun scope Φ => (Extension.shortCircuitResult (sp := sp) .implies
          (pa.uniform h) (pb.uniform h)).infer scope Φ,
        fun rel => Extension.shortCircuitResult .implies (pa.uniform rel) (pb.uniform rel)⟩
    all_goals
      have ra := pa.read
      have rb := pb.read
      rw [Machine.visit]
      simp only [beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,ra,rb]
      -- Only <= also inspects the left operand for set inclusion.
      first | rfl | rcases (pa.uniform h).hint with hh | hh <;> rw [hh] <;> rfl

theorem quantifiedCompile {v} (fields : env.fields = cs.map Column.binder)
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (hit : quantified env e = some (v,u)) (w) (safe : w ≠ some Machine.Shape.nat) :
    ∃ t, Emitted (.method cs) ctx l env.vars e v.kind u 256 w t :=
  (nestedCompile fields h 253).1 hit w safe

/-- A choice domain spends the first visit on the range or set constructor. -/
def choiceItem := operand 255 (nested 252).1

theorem choiceItemCompile {v} (fields : env.fields = cs.map Column.binder)
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (hit : choiceItem env e = some (v,u)) (w) (safe : w ≠ some Machine.Shape.nat) :
    ∃ t, Emitted (.method cs) ctx l env.vars e v.kind u 255 w t :=
  operandCompile fields h (nestedCompile fields h 252).1 hit w safe

end B1.V1.Actions.Rules
