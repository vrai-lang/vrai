import ActionAssembly

/- F0028 B1. One rule for each action form, over an arbitrary scalar
   reader. A new scalar operator needs only its own Emitted proof. The
   rules never mention a model, a field name or a source position. -/
namespace B1.V1.Actions.Rules
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
  {bs : Lex.Names} {mode : Mode} {s : SourceSem.Env} {ρ : TypedTLA.ValEnv}
  {hs : List Machine.Helper} {d fuel more : Nat} {e a b : Expr} {ss : List Stmt}
  {next : Machine.Continue} {q : Size} {v : Lex.Value}

abbrev Meaning := Nat → SourceSem.Env → SourceSem.Run
abbrev Reads := Lex.Env → Expr → Option (Lex.Value × Size)

-- The statement reader gives no special meaning to this right hand side:
-- it is not a record, a method of a local state or a draw.
def Direct (l : Machine.Layout) (e : Expr) : Prop :=
  Machine.localRecord l e = false ∧ domain e = none ∧ ∀ recv xs,
    Machine.actionValue l recv xs e = Machine.expression l recv xs none e

/-- What the action rules need from a scalar reader. `good` is the reader's
own scope invariant. A local binding must preserve it. -/
structure Scalars (cs : Columns) (ctx : SourceSem.Ctx) (read : Reads)
    (good : Machine.Layout → Lex.Env → Prop) : Prop where
  schema : ∀ {l env}, good l env → Schema cs ctx l
  fields : ∀ {l env}, good l env → env.fields = cs.map Column.binder ∧
    env.record = l.owner ∧ env.receiver = true
  under : ∀ {l env}, good l env → ∀ b hint,
    good (push l b.name hint) {env with vars := b :: env.vars}
  direct : ∀ {l env e v q}, good l env → read env e = some (v,q) → Direct l e
  compile : ∀ {l env s ρ e v q}, good l env → Runtime (.method cs) env.vars ctx l s ρ →
    read env e = some (v,q) → ∀ w, w ≠ some Machine.Shape.nat →
      ∃ t, Emitted (.method cs) ctx l env.vars e v.kind q 256 w t

theorem mono {read src} (h : Emits mode cs ctx l bs fuel read src) (le : fuel ≤ more) :
    Emits mode cs ctx l bs more read src := by
  obtain ⟨code,hit,ev,run⟩ := h
  exact ⟨code,hit,ev,fun r j enough depth => run r j (Nat.le_trans le enough) depth⟩

private theorem empty (bad : Bool) : Agrees cs ctx (.done [] bad) ([],bad) :=
  ⟨[],by simp,rfl,rfl⟩

/-- A false guard leaves no candidate, a faulting guard leaves only the fault. -/
theorem require {i : Span} {t} (plain : Direct l a)
    (first : Emitted (.method cs) ctx l env.vars a .flag q 256 none t)
    (bound : 2*q.expanded ≤ fuel) (rest : Sequence cs ctx l env fuel next ss b) :
    Sequence cs ctx l env fuel next (.require a i :: ss) b := by
  obtain ⟨u,hit,typed,go⟩ := rest
  have read : Machine.actionValue l true (Flat.names env.vars) a = some t :=
    (plain.2.2 _ _).trans first.read
  refine ⟨.require t u,?_,?_,?_⟩
  · simp only [Machine.statements,read,hit,bind,Option.bind_some]; rfl
  · intro Γ scope
    obtain ⟨_,shape,ev,_⟩ := first.infer scope Machine.Signatures.empty
    cases Option.some.inj shape
    obtain ⟨body⟩ := typed scope
    exact ⟨.require ev body⟩
  · intro s ρ rel j h depth
    have seen := (first.uniform rel).run [] j (by omega) depth (fun _ => none)
    change Related .flag _ (t.eval depth ρ) at seen
    rw [execute,SourceSem.runBlockWith,Machine.Step.run]
    generalize SourceSem.eval j ctx s a = y, t.eval depth ρ = z at seen ⊢
    cases seen with
    | fault => exact empty true
    | ok same =>
      cases same with
      | flag f =>
        cases f
        · exact empty false
        · exact go rel j h depth

private theorem bound {x : Ident} {p r k t ss code} (plain : Direct l e)
    (ok : Machine.variableName l x.text = true)
    (hit : Machine.expression l true (Flat.names env.vars) none e = some t)
    (rest : Machine.statements true next ss (push l x.text (Machine.hint l e))
      (x.text :: Flat.names env.vars) = some code) :
    Machine.statements true next (localLet x p r k e :: ss) l (Flat.names env.vars) =
      some (.letVal x.text t code) := by
  obtain ⟨no,dom,read⟩ := plain
  rw [localLet,Machine.statements.eq_def]
  simp only [ok,no,Bool.false_eq_true,ite_false,read,hit]
  change (do
    let next ← Machine.statements true next ss
      (push l x.text ((domain e).elim (Machine.hint l e) (fun d => Machine.element (Machine.hint l d))))
      (x.text :: Flat.names env.vars)
    if let some a := domain e then
      return Machine.Step.over x.text (← Machine.expression l true (Flat.names env.vars) none a) next
    return Machine.Step.letVal x.text t next) = _
  rw [dom,Option.elim_none,rest]
  rfl

/-- One evaluation before the rest. Its fault is the fault of the branch. -/
theorem letIn {x : Ident} {i j k : Span} {t} (h : Runtime (.method cs) env.vars ctx l s ρ)
    (plain : Direct l a)
    (step : Lex.extend env.vars ⟨x.text,x.span,v.kind⟩ = some (⟨x.text,x.span,v.kind⟩ :: env.vars))
    (first : Emitted (.method cs) ctx l env.vars a v.kind q 256 none t)
    (enough : 2*q.expanded ≤ fuel)
    (rest : Sequence cs ctx (push l x.text (Machine.hint l a))
      {env with vars := ⟨x.text,x.span,v.kind⟩ :: env.vars} fuel next ss b) :
    Sequence cs ctx l env fuel next (localLet x i j k a :: ss) b := by
  obtain ⟨u,hit,typed,go⟩ := rest
  obtain ⟨name,_⟩ := h.locals.variable (step_eq step).2
  refine ⟨_,bound plain name first.read hit,?_,?_⟩
  · intro Γ scope
    obtain ⟨_,shape,ev,_⟩ := first.infer scope Machine.Signatures.empty
    obtain ⟨body⟩ := typed (scope.under step shape)
    exact ⟨.letVal _ ev body⟩
  · intro s ρ rel n hn depth
    have val := first.uniform rel
    have seen := val.run [] n (by omega) depth (fun _ => none)
    change Related _ _ (t.eval depth ρ) at seen
    rw [execute,localLet,SourceSem.runBlockWith,Machine.Step.run]
    simp only [SourceSem.patternName,Option.any_none]
    generalize SourceSem.eval n ctx s a = y, t.eval depth ρ = z at seen ⊢
    cases seen with
    | fault => exact empty true
    | ok same => exact go (rel.enter step same (val.known n (by omega)) val.hint []) n hn depth

/-- One expression of an action, read by the walker and run by the source. -/
def Walks (cs : Columns) (ctx : SourceSem.Ctx) (hs : List Machine.Helper) (l : Machine.Layout)
    (bs : Lex.Names) (d fuel : Nat) (e : Expr) : Prop :=
  Emits (.method cs) cs ctx l bs fuel (Machine.walk hs true d l (Flat.names bs) e)
    (fun j s => SourceSem.run j ctx s e)

theorem block {p sp : Span}
    (h : Sequence cs ctx l env fuel (fun c ys => Machine.walk hs true d c ys b) ss b) :
    Walks cs ctx hs l env.vars (d+1) (fuel+1) (.mk (.block (.mk ss b p)) sp) := by
  obtain ⟨step,read,body,run⟩ := h
  refine ⟨step,read,body,?_⟩
  intro u δ r j enough depth
  cases j with
  | zero => omega
  | succ j => exact run r j (by omega) depth

/-- The producer emits two complementary guards for an action conditional.
A fault in the test leaves both branches empty and the combined fault set. -/
theorem branch {test : Expr} {p sp : Span} {t}
    (guarded : Emitted (.method cs) ctx l env.vars test .flag q 256 (some .bool) t)
    (bound : 2*q.expanded ≤ fuel)
    (yes : Sequence cs ctx l env fuel (fun c ys => Machine.walk hs true d c ys a) ss a)
    (no : Walks cs ctx hs l env.vars d fuel b) :
    Walks cs ctx hs l env.vars (d+1) (fuel+1) (.mk (.if_ test (.mk ss a p) (some b)) sp) := by
  obtain ⟨x,rx,tx,runX⟩ := yes
  obtain ⟨y,ry,ty,runY⟩ := no
  have read : Machine.expression l true (Flat.names env.vars) (some .bool) test = some t :=
    guarded.read
  refine ⟨Machine.chooseBranch t x y,?_,?_,?_⟩
  · rw [Machine.walk]
    simp only [read,rx,ry,bind,Option.bind_some] <;> rfl
  · intro Γ scope
    obtain ⟨_,shape,ev,_⟩ := guarded.infer scope Machine.Signatures.empty
    cases Option.some.inj shape
    obtain ⟨left⟩ := tx scope
    obtain ⟨right⟩ := ty scope
    exact ⟨.either (.require ev left) (.require (.negate ev) right)⟩
  · intro s ρ rel j enough depth
    obtain _ | j := j
    · omega
    have seen := (guarded.uniform rel).run [] j (by omega) depth (fun _ => none)
    change Related .flag _ (t.evalIn depth (fun _ => none) ρ) at seen
    dsimp only
    rw [SourceSem.run]
    simp only [Machine.chooseBranch,Machine.Step.run,Machine.Term.eval,Machine.Term.evalIn]
    generalize SourceSem.eval j ctx s test = src,
      t.evalIn depth (fun _ => none) ρ = dst at seen ⊢
    cases seen with
    | fault => exact empty true
    | ok same =>
      cases same with
      | flag f =>
        cases f
        · exact runY rel j (by omega) depth
        · change Agrees cs ctx (execute ctx ss a j s) (Machine.together (x.run depth ρ) ([],false))
          simp only [Machine.together,List.append_nil,Bool.or_false]
          exact runX rel j (by omega) depth

/-- Alternatives keep source order and repetitions. Every arm runs, also
beside an arm that faults. -/
theorem any {es : List Expr} {sp : Span} (ne : es ≠ [])
    (arms : ∀ e ∈ es, Walks cs ctx hs l bs d fuel e) :
    Walks cs ctx hs l bs (d+1) (fuel+1) (.mk (.any [] (.arms es)) sp) := by
  obtain ⟨step,read,body,run⟩ := choices ne arms
  refine ⟨step,?_,body,?_⟩
  · obtain ⟨xs,mapped,packed⟩ := Option.bind_eq_some_iff.mp read
    rw [Machine.walk]
    change (es.mapM (Machine.walk hs true d l (Flat.names bs)) >>= fun ys =>
      Machine.pack Machine.Step.either ys >>= fun b => some b) = _
    rw [mapped]
    change (Machine.pack Machine.Step.either xs >>= fun b => some b) = _
    rw [packed]; rfl
  · intro u δ r j enough depth
    cases j with
    | zero => omega
    | succ j => exact (run r j (by omega) depth).finish

def setBinder (x : Ident) (p q r k : Span) (items : List Expr) : Binder :=
  .mk (.mk (.path ⟨[x],p⟩) q) (.in_ (.mk (.set items) r)) k

def flagDomain (x : Ident) (p q r i j k : Span) (a b : Bool) :=
  setBinder x p q r k [.mk (.bool a) i,.mk (.bool b) j]

def flagValues (i j : Span) (a b : Bool) : Machine.Term :=
  .insert (Flat.raw (.mk (.bool a) i)) (.singleton (Flat.raw (.mk (.bool b) j)))

private theorem iterations {x : Ident} {p q r k items t}
    (valid : Machine.variableName l x.text = true) (ne : x.text.isEmpty = false)
    (values : Machine.expression l true (Flat.names bs) none (.mk (.set items) r) = some t) :
    Machine.iterations Machine.expression l true (Flat.names bs) [setBinder x p q r k items] =
      some (push l x.text none,x.text :: Flat.names bs,[⟨x.text,t,[]⟩]) := by
  have notEmpty : x.text ≠ "" := by intro eq; rw [eq] at ne; contradiction
  simp [setBinder,Machine.iterations,values,valid,notEmpty,Machine.distinct,guard,
    Machine.hint,Machine.element,push] <;> rfl

def boundCode (hs : List Machine.Helper) (d : Nat) (l : Machine.Layout) (xs : List String) :
    AnyBody → Option Machine.Step
  | .block (.mk ss e _) => Machine.statements true (fun c ys => Machine.walk hs true d c ys e) ss l xs
  | .arms es => alternatives (Machine.walk hs true d l xs) es

def runBound (ctx : SourceSem.Ctx) (body : AnyBody) (j : Nat) (s : SourceSem.Env) :=
  match body with
  | .block b => execute ctx (SourceSem.blockParts b).1 (SourceSem.blockParts b).2 j s
  | .arms es => SourceSem.Run.concat (es.map (SourceSem.run j ctx s))

def BoundBody (cs : Columns) (ctx : SourceSem.Ctx) (hs : List Machine.Helper) (d : Nat)
    (l : Machine.Layout) (bs : Lex.Names) (fuel : Nat) (body : AnyBody) :=
  Emits (.method cs) cs ctx l bs fuel (boundCode hs d l (Flat.names bs) body) (runBound ctx body)

theorem readIteration {x : String} {b t body sp code hint}
    (it : Machine.iterations Machine.expression l true (Flat.names bs) [b] =
      some (push l x hint,x :: Flat.names bs,[⟨x,t,[]⟩]))
    (hit : boundCode hs d (push l x hint) (x :: Flat.names bs) body = some code) :
    Machine.walk hs true (d+1) l (Flat.names bs) (.mk (.any [b] body) sp) =
      some (.over x t code) := by
  rw [Machine.walk]
  simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,it,bind,Option.bind_some]
  cases body with
  | block body =>
    cases body
    dsimp only
    simp only [boundCode] at hit
    rw [hit]; rfl
  | arms es =>
    dsimp only
    obtain ⟨xs,mapped,packed⟩ := Option.bind_eq_some_iff.mp hit
    rw [mapped]
    change (Machine.pack Machine.Step.either xs >>= fun a => some (Machine.Step.over x t a)) = _
    rw [packed]; rfl

/-- The two written Booleans form a set. Equal entries run once and
distinct entries run false first, regardless of the written order. -/
theorem chooseFlags {x : Ident} {p q r i j k a b source sp}
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (step : Lex.extend env.vars ⟨x.text,x.span,.flag⟩ = some (⟨x.text,x.span,.flag⟩ :: env.vars))
    (body : BoundBody cs ctx hs d (push l x.text none)
      (⟨x.text,x.span,.flag⟩ :: env.vars) fuel source) :
    Walks cs ctx hs l env.vars (d+1) (max 3 fuel + 1)
      (.mk (.any [flagDomain x p q r i j k a b] source) sp) := by
  obtain ⟨code,hit,typed,go⟩ := body
  obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
  refine ⟨.over x.text (flagValues i j a b) code,?_,?_,?_⟩
  · exact readIteration (iterations valid ne rfl) hit
  · intro Γ scope
    obtain ⟨inner⟩ := typed (scope.under step (show shapeOf .flag = some .bool from rfl))
    have lit (f : Bool) (p : Span) :
        Machine.ValueIn Machine.Signatures.empty Γ (Flat.raw (.mk (.bool f) p)) .bool :=
      .piece (.raw (t := .scalar .bool) rfl rfl (.bool f (.inl rfl)))
    exact ⟨.over _ (.insert (lit a i) (.singleton (lit b j))) inner⟩
  · intro s ρ rel n enough depth
    obtain ⟨n,rfl⟩ : ∃ j, n = j+4 := ⟨n-4,by omega⟩
    have one (v : Bool) := go (rel.enter step (.flag v) .flag (.inl rfl) []) (n+3) (by omega) depth
    cases a <;> cases b
    · cases source <;> exact (one false).join (empty false)
    · cases source <;> exact (one false).join ((one true).join (empty false))
    · cases source <;> exact (one false).join ((one true).join (empty false))
    · cases source <;> exact (one true).join (empty false)

/-- Evaluate the domain once, before binding. A fault has no iterations. -/
theorem drawScalar {x : Ident} {p u r k source sp t kind}
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (step : Lex.extend env.vars ⟨x.text,x.span,kind⟩ = some (⟨x.text,x.span,kind⟩ :: env.vars))
    (item : Emitted (.method cs) ctx l env.vars a kind q 255 none t)
    (body : BoundBody cs ctx hs d (push l x.text none)
      (⟨x.text,x.span,kind⟩ :: env.vars) fuel source) :
    Walks cs ctx hs l env.vars (d+1) (max (2*q.expanded+2) fuel + 1)
      (.mk (.any [setBinder x p u r k [a]] source) sp) := by
  obtain ⟨code,hit,typed,go⟩ := body
  obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
  refine ⟨.over x.text (.singleton t) code,?_,?_,?_⟩
  · refine readIteration (iterations valid ne ?_) hit
    have result : Machine.visit 255 l true (Flat.names env.vars) none a = some t := item.read
    rw [Machine.expression,Machine.visit]
    simp [Machine.element,result,Machine.nonemptySet]
  · intro Γ scope
    obtain ⟨_,shape,ev,_⟩ := item.infer scope Machine.Signatures.empty
    obtain ⟨inner⟩ := typed (scope.under step shape)
    exact ⟨.over _ (.singleton ev) inner⟩
  · intro s ρ rel n enough depth
    obtain ⟨n,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
    have val := item.uniform rel
    have known := val.known (n+1) (by omega)
    have ty : SourceSem.domainTyWith ctx (SourceSem.tyOf ctx (n+2) s.tys)
        (.in_ (.mk (.set [a]) r)) = SourceSem.tyOf ctx (n+1) s.tys a := by
      simp only [SourceSem.domainTyWith,SourceSem.tyOf,List.map_cons,List.map_nil]
      generalize SourceSem.tyOf ctx (n+1) s.tys a = y at known ⊢
      cases known <;> rfl
    have seen := val.run [] n (by omega) depth (fun _ => none)
    change Related _ _ (t.eval depth ρ) at seen
    dsimp only
    rw [SourceSem.run,Machine.Step.run]
    simp only [setBinder,SourceSem.bindersWith,SourceSem.binderParts,SourceSem.patternName,
      SourceSem.domain,SourceSem.eval,SourceSem.support,SourceSem.mapM',ty,
      Machine.Term.eval,Machine.Term.evalIn]
    unfold Machine.Term.eval at seen
    generalize SourceSem.eval n ctx s a = y, t.evalIn depth (fun _ => none) ρ = z at seen ⊢
    cases seen with
    | fault => exact empty true
    | ok same =>
      have one := go (rel.enter step same known (.inl rfl) []) (n+2) (by omega) depth
      cases same <;> cases source <;> exact one.join (empty false)

private def ordered (a b : Int) :=
  if a = b then [a] else if a < b then [a,b] else [b,a]

private theorem orderPair (a b : Int) :
    SourceSem.canon [.int a,.int b] = some ((ordered a b).map SourceSem.Val.int) ∧
    TypedTLA.sortVals (TypedTLA.canonSet [.int a,.int b]) =
      (ordered a b).map TypedTLA.Val.int := by
  have lt (x y : Int) : TypedTLA.Val.lt (.int x) (.int y) ↔ x < y := by
    change compare x y = .lt ↔ x < y
    by_cases h : x < y <;> by_cases e : x = y <;> simp [compare,compareOfLessAndEq,h,e]
  rcases Int.lt_trichotomy a b with h | rfl | h
  all_goals
    simp [ordered,SourceSem.canon,SourceSem.insert,SourceSem.before,SourceSem.scalarKey,
      TypedTLA.canonSet,TypedTLA.sortVals,TypedTLA.insertSorted,TypedTLA.dedupSorted,lt]
  · simp [h,Int.ne_of_lt h,TypedTLA.dedupSorted,TypedTLA.sortVals,TypedTLA.insertSorted,lt]
  · have notLt : ¬ a < b := by omega
    simp [h,notLt,Int.ne_of_lt h,Ne.symm (Int.ne_of_lt h),TypedTLA.dedupSorted,
      TypedTLA.sortVals,TypedTLA.insertSorted,lt]

-- A local can carry a range type. The source needs identical element
-- types to infer the binder, so only use forms that cannot return a range.
def plainInt : Expr → Bool
  | .mk (.int _) _ | .mk (.unary .neg _) _ => true
  | .mk (.binary .add ..) _ | .mk (.binary .sub ..) _ | .mk (.binary .mul ..) _
  | .mk (.binary .div ..) _ | .mk (.binary .rem ..) _ => true
  | _ => false

private theorem intType {n : Nat} (ok : plainInt e = true)
    (ty : HasType .int (SourceSem.tyOf ctx (n+1) s.tys e)) :
    SourceSem.tyOf ctx (n+1) s.tys e = some .int := by
  generalize eq : SourceSem.tyOf ctx (n+1) s.tys e = t at ty ⊢
  cases ty with
  | int => rfl
  | range lo hi =>
    unfold plainInt at ok
    split at ok <;> try contradiction
    all_goals
      simp only [SourceSem.tyOf] at eq
      repeat' first | cases eq | split at eq

theorem chooseIntegers {x : Ident} {p q r k source sp a b ta tb u w}
    (h : Runtime (.method cs) env.vars ctx l s ρ)
    (step : Lex.extend env.vars ⟨x.text,x.span,.int⟩ = some (⟨x.text,x.span,.int⟩ :: env.vars))
    (pa : plainInt a = true) (pb : plainInt b = true)
    (first : Emitted (.method cs) ctx l env.vars a .int u 255 none ta)
    (second : Emitted (.method cs) ctx l env.vars b .int w 255 none tb)
    (body : BoundBody cs ctx hs d (push l x.text none)
      (⟨x.text,x.span,.int⟩ :: env.vars) fuel source) :
    Walks cs ctx hs l env.vars (d+1) (max (max (2*u.expanded) (2*w.expanded) + 2) fuel + 1)
      (.mk (.any [setBinder x p q r k [a,b]] source) sp) := by
  obtain ⟨code,hit,typed,go⟩ := body
  obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
  refine ⟨.over x.text (.insert ta (.singleton tb)) code,?_,?_,?_⟩
  · refine readIteration (iterations valid ne ?_) hit
    have left : Machine.visit 255 l true (Flat.names env.vars) none a = some ta := first.read
    have right : Machine.visit 255 l true (Flat.names env.vars) none b = some tb := second.read
    rw [Machine.expression,Machine.visit]
    simp [Machine.element,left,right,Machine.nonemptySet]
  · intro Γ scope
    obtain ⟨sl,hl,left,_⟩ := first.infer scope Machine.Signatures.empty
    obtain ⟨sr,hr,right,_⟩ := second.infer scope Machine.Signatures.empty
    cases Option.some.inj (show some Machine.Shape.int = some sl from hl)
    cases Option.some.inj (show some Machine.Shape.int = some sr from hr)
    obtain ⟨inner⟩ := typed (scope.under step (show shapeOf .int = some .int from rfl))
    exact ⟨.over _ (.insert left (.singleton right)) inner⟩
  · intro s ρ rel n enough depth
    obtain ⟨n,rfl⟩ : ∃ j, n = j+3 := ⟨n-3,by omega⟩
    have one (z : Int) := go (rel.enter step (.int z) .int (.inl rfl) []) (n+2) (by omega) depth
    have ty : SourceSem.domainTyWith ctx (SourceSem.tyOf ctx (n+2) s.tys)
        (.in_ (.mk (.set [a,b]) r)) = some .int := by
      have ka := (first.uniform rel).known (n+1) (by omega)
      have kb := (second.uniform rel).known (n+1) (by omega)
      simp only [SourceSem.domainTyWith,SourceSem.tyOf,List.map_cons,List.map_nil]
      rw [intType pa ka,intType pb kb]
      rfl
    have left := (first.uniform rel).run [] n (by omega) depth (fun _ => none)
    have right := (second.uniform rel).run [] n (by omega) depth (fun _ => none)
    change Related _ _ (ta.evalIn depth (fun _ => none) ρ) at left
    change Related _ _ (tb.evalIn depth (fun _ => none) ρ) at right
    dsimp only
    rw [SourceSem.run,Machine.Step.run]
    simp only [setBinder,SourceSem.bindersWith,SourceSem.binderParts,SourceSem.patternName,
      SourceSem.domain,SourceSem.eval,SourceSem.support,SourceSem.mapM',ty,
      Machine.Term.eval,Machine.Term.evalIn]
    generalize SourceSem.eval n ctx s a = la, ta.evalIn depth (fun _ => none) ρ = ma at left ⊢
    generalize SourceSem.eval n ctx s b = lb, tb.evalIn depth (fun _ => none) ρ = mb at right ⊢
    cases left with
    | fault => exact empty true
    | ok fst =>
      cases right with
      | fault => cases fst; exact empty true
      | ok snd =>
        cases fst with
        | int a =>
          cases snd with
          | int b =>
            simp only [bind,SourceSem.Res.bind,pure,(orderPair a b).1,(orderPair a b).2]
            by_cases eq : a = b
            · simp only [ordered,ite_eq_left eq]
              cases source <;> exact (one a).join (empty false)
            by_cases lt : a < b
            · simp only [ordered,ite_eq_right eq,ite_eq_left lt]
              cases source <;> exact (one a).join ((one b).join (empty false))
            · simp only [ordered,ite_eq_right eq,ite_eq_right lt]
              cases source <;> exact (one b).join ((one a).join (empty false))

/-- A bare receiver contributes one unchanged candidate, even among duplicates. -/
theorem stutter {sp : Span} (nonempty : cs ≠ []) :
    Walks cs ctx hs l bs (d+1) 2 (.mk .selfValue sp) := by
  refine ⟨.give (.name "self"),rfl,?_,?_⟩
  · intro Γ scope
    have term : Nonempty (Machine.ValueIn Machine.Signatures.empty Γ (.name "self") (packed cs)) := by
      match cs with
      | [] => contradiction
      | [c] => exact Receiver.evidence (show Scope [c] bs Γ from scope) 0
      | c :: e :: rest =>
        have h := Scope.self scope
        refine ⟨.piece (.ref "self" ?_)⟩
        simp [Machine.other,Raw.path,h,packed,tuple,Machine.Shape.scalar?,guard]
    obtain ⟨ev⟩ := term
    exact ⟨.give ev⟩
  · intro s ρ rel j enough depth
    obtain ⟨σ,r⟩ := rel
    obtain ⟨j,rfl⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
    dsimp only
    rw [SourceSem.run,Machine.Step.run,Machine.Term.eval,machine_name r.target]
    simp only [SourceSem.eval,SourceSem.support,r.source]
    exact ⟨[σ],by simpa using r.same,rfl,rfl⟩

def selfCall (m : Ident) (recv site : Span) : Expr :=
  .mk (.method (.mk .selfValue recv) m []) site

/-- An action method without parameters that a call may enter. Its body
is related from an empty local scope for every ambient environment, so
no local of a caller can reach it. -/
structure Callee (cs : Columns) (ctx : SourceSem.Ctx) (hs : List Machine.Helper)
    (fuel : Nat) (key : String) (f : FnItem) (h : Machine.Helper) (c : Machine.Layout) : Prop where
  source : SourceSem.method? ctx .action key = some f
  target : hs.find? (·.key == key) = some h
  formals : f.params = []
  params : h.params = []
  schema : Schema cs ctx c
  tags : c.tags = []
  constants : c.constants = []
  body : Runs (.method cs) cs ctx c [] fuel
    (execute ctx (SourceSem.blockParts f.body).1 (SourceSem.blockParts f.body).2) h.body

private theorem enter {f : FnItem} {m : Ident} {p sp : Span} {r : SourceSem.Val} {j : Nat}
    (hit : SourceSem.method? ctx .action m.text = some f) (none : f.params = [])
    (self : s.self = some r) :
    SourceSem.run (j+2) ctx s (selfCall m p sp) =
      execute ctx (SourceSem.blockParts f.body).1 (SourceSem.blockParts f.body).2 (j+1)
        ⟨[],some r,[]⟩ := by
  rw [selfCall,SourceSem.run]
  simp only [SourceSem.isSelf,ite_true,hit,none,SourceSem.eval,SourceSem.support,self]
  rfl

/-- A terminal self call has exactly the candidates of its body, in
order and with repetitions, and exactly its fault. -/
theorem call {f h c} {m : Ident} {p sp : Span} (k : Callee cs ctx hs fuel m.text f h c) :
    Walks cs ctx hs l bs (d+1) (max (fuel+1) 2) (selfCall m p sp) := by
  obtain ⟨ev,run⟩ := k.body
  refine ⟨h.body,?_,?_,?_⟩
  · rw [selfCall,Machine.walk]
    simp [Machine.invoke,k.target,k.params,guard]
  · intro Γ scope
    exact ev (show Scope cs [] Γ from ⟨by simp [InScope,Lex.lookup],Scope.self scope⟩)
  · intro s ρ rel j enough depth
    obtain ⟨σ,r⟩ := rel
    obtain ⟨j,rfl⟩ : ∃ i, j = i+2 := ⟨j-2,by omega⟩
    dsimp only
    rw [enter k.source k.formals r.source]
    exact run (Rel.runtime (σ := σ) ⟨k.schema,Typed.empty k.tags k.constants,r.same,rfl,r.target⟩)
      (j+1) (by omega) depth

/-- The source faults exactly when the emitted step does, beside the same
number of candidates. -/
theorem faults {src out} (h : Agrees cs ctx src out) :
    ∃ rows, src = .done rows out.2 ∧ rows.length = out.1.length := by
  obtain ⟨rows,_,rfl,eq⟩ := h
  exact ⟨_,rfl,by simp [eq]⟩

private theorem listed {xs ys : List SourceSem.Val}
    (h : SourceSem.Vals.ofList xs = SourceSem.Vals.ofList ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      injection h with a b
      rw [a,ih b]

private theorem sole {owner} {σ τ : State cs} (a : Receiver.Matches σ) (b : Receiver.Matches τ)
    (h : record owner σ = record owner τ) : value σ = value τ := by
  injection h with _ _ vs
  have eq (i : Fin cs.length) : (σ i).1 = (τ i).1 := by
    simpa using congrArg (fun xs => xs[i.val]?) (listed vs)
  have same : (fun i => (σ i).2) = fun i => (τ i).2 := by
    funext i
    have x := a i
    have y := b i
    rw [eq i] at x
    generalize (σ i).2 = u, (τ i).2 = w, (τ i).1 = z, (cs.get i).kind = k at x y
    cases x <;> cases y <;> rfl
  unfold value
  rw [same]

/-- One source meaning has one emitted observation. -/
theorem unique {src x y} (p : Agrees cs ctx src x) (r : Agrees cs ctx src y) : x = y := by
  obtain ⟨as,ha,rfl,xa⟩ := p
  obtain ⟨bs,hb,eq,yb⟩ := r
  injection eq with rows bad
  refine Prod.ext ?_ bad
  rw [xa,yb]
  clear xa yb
  induction as generalizing bs with
  | nil => cases bs <;> first | rfl | cases rows
  | cons a as ih =>
    cases bs with
    | nil => cases rows
    | cons b bs =>
      injection rows with head tail
      rw [List.map_cons,List.map_cons,
        sole (ha a (by simp)) (hb b (by simp)) head,
        ih (fun z m => ha z (List.mem_cons_of_mem _ m)) bs
          (fun z m => hb z (List.mem_cons_of_mem _ m)) tail]

/-- A step with another observation at one related state, such as a step
with a changed guard, is not a translation of the source. -/
theorem rejected {src} {code other : Machine.Step} (good : Runs mode cs ctx l bs fuel src code)
    (state : Runtime mode bs ctx l s ρ) {depth}
    (differs : code.run depth ρ ≠ other.run depth ρ) :
    ¬ Runs mode cs ctx l bs more src other := fun bad =>
  differs (unique (good.2 state (max fuel more) (Nat.le_max_left ..) depth)
    (bad.2 state (max fuel more) (Nat.le_max_right ..) depth))

end B1.V1.Actions.Rules
