import ActionRules
import ScalarCompile

namespace B1.V1.Actions.Rules
open Surface F0029 Receiver Strict

variable {cs : Columns} {ctx : SourceSem.Ctx} {l : Machine.Layout} {env : Lex.Env}
    {s : SourceSem.Env} {ρ : TypedTLA.ValEnv} {bs : Lex.Names}
    {x : Ident} {p q r i j k m sp : Span} {a b : Bool} {e : Expr} {t : Machine.Term} {u : Size}

private def flags (a b : Bool) := if a = b then [a] else [false,true]

private theorem everyFlag (xs : List Bool) (src : Bool → SourceSem.Res SourceSem.Val)
    (dst : TypedTLA.Val → TypedTLA.EvalRes)
    (run : ∀ v, Related .flag (src v) (dst (.bool v))) :
    Related .flag (SourceSem.allOf src xs)
      (Machine.every dst (xs.map TypedTLA.Val.bool)) := by
  induction xs with
  | nil => exact .ok (.flag true)
  | cons v vs ih =>
    have same := run v
    rw [SourceSem.allOf,List.map_cons,Machine.every]
    generalize src v = y, dst (.bool v) = z at same ⊢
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
private theorem someFlag (xs : List Bool) (src : Bool → SourceSem.Res SourceSem.Val)
    (dst : TypedTLA.Val → TypedTLA.EvalRes)
    (run : ∀ v, Related .flag (src v) (dst (.bool v))) :
    Related .flag (SourceSem.anyOf src xs)
      (invert (Machine.every (fun v => invert (dst v)) (xs.map TypedTLA.Val.bool))) := by
  induction xs with
  | nil => exact .ok (.flag false)
  | cons v vs ih =>
    have same := run v
    rw [SourceSem.anyOf,List.map_cons,Machine.every]
    generalize src v = y, dst (.bool v) = z at same ⊢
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

private def quantExpr (ex : Bool) (x : Ident) (p q r i j k m sp : Span) (a b : Bool) (e : Expr) : Expr :=
  .mk (.quant (if ex then .exists_ else .all) [setBinder x p q r k [.mk (.bool a) i,.mk (.bool b) j]] (.mk [] e m)) sp

private theorem quantResult {ex : Bool}
    (step : Lex.extend bs ⟨x.text,x.span,.flag⟩ = some (⟨x.text,x.span,.flag⟩ :: bs))
    (body : Emitted (.method cs) ctx (push l x.text none) (⟨x.text,x.span,.flag⟩ :: bs)
      e .flag u 255 (some .bool) t)
    (rel : Runtime (.method cs) bs ctx l s ρ) :
    Result (.method cs) bs ctx l s ρ (quantExpr ex x p q r i j k m sp a b e)
      .flag (node [Extension.pairSize,u]) (quantTerm ex x.text (Extension.flagPairTerm a b i j) t) := by
  constructor
  · intro n hn
    cases n with
    | zero => change 2 * (1 + _) ≤ 0 at hn; omega
    | succ => exact .flag
  · intro n hn; cases ex <;> rfl
  · cases ex <;> exact .inl rfl
  · intro Γ scope Φ
    have lit (v : Bool) (sp : Span) :
        Machine.ValueIn Φ Γ (Flat.raw (.mk (.bool v) sp)) .bool :=
      .piece (.raw (t := .scalar .bool) rfl rfl (.bool v (.inl rfl)))
    obtain ⟨_,shape,ev,_⟩ := body.infer (scope.under step (show shapeOf .flag = some .bool from rfl)) Φ
    cases Option.some.inj shape
    cases ex
    · exact ⟨.bool,rfl,⟨.all _ (.insert (lit a i) (.singleton (lit b j))) ev⟩⟩
    · exact ⟨.bool,rfl,⟨.negate (.all _ (.insert (lit a i) (.singleton (lit b j))) (.negate ev))⟩⟩
  · intro xs n hn depth δ
    simp only [Extension.pairSize,node,leaf,maxOf,List.map_cons,List.map_nil,List.foldr_cons,
      List.foldr_nil] at hn
    obtain ⟨n,rfl⟩ : ∃ j, n = j+4 := ⟨n-4,by omega⟩
    have run (v : Bool) := (body.uniform (rel.enter step (.flag v) .flag (.inl rfl) xs)).run
      [] (n+2) (by omega) depth δ
    let src := fun v => SourceSem.eval (n+2) ctx (s.bind x.text (.bool v) (some .bool)) e
    let dst := fun v => t.evalIn depth δ ((stage ρ xs).extend x.text v)
    cases ex
    · have all := everyFlag (flags a b) src dst run
      cases a <;> cases b <;> exact all
    · have existsResult := someFlag (flags a b) src dst run
      cases a <;> cases b <;> exact existsResult

def quantified : Reads := fun env e => match e with
  | .mk (.quant quant [.mk (.mk (.path ⟨[x],_⟩) _)
      (.in_ (.mk (.set [.mk (.bool _) _,.mk (.bool _) _]) _)) _] (.mk [] body _)) _ => do
    guard (quant == .all || quant == .exists_)
    let bs ← Lex.extend env.vars ⟨x.text,x.span,.flag⟩
    let (v,q) ← Extension.read {env with vars := bs} [] true 127 body
    guard (v.kind == .flag)
    guard (decide (q.height ≤ 255))
    return (⟨.flag,[]⟩,node [Extension.pairSize,q])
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
    obtain ⟨_,allowed,bs,step,⟨v,u⟩,lex,_,kind,_,room,eq⟩ := hit
    obtain ⟨ex,rfl⟩ : ∃ ex : Bool, quant = if ex then .exists_ else .all := by
      cases quant <;> first | exact ⟨false,rfl⟩ | exact ⟨true,rfl⟩ | contradiction
    cases eq
    cases (step_eq step).1
    obtain ⟨valid,ne⟩ := h.locals.variable (step_eq step).2
    have seed := h.enter step (.flag false) .flag (.inl rfl) []
    obtain ⟨t,em⟩ := Extension.compile (mode := .method cs)
      (env := {env with vars := ⟨x.text,x.span,.flag⟩ :: env.vars}) fields seed lex
      (of_decide_eq_true room) (w := some .bool) (by decide)
    rw [show v.kind = .flag from eq_of_beq kind] at em
    refine ⟨quantTerm ex x.text (Extension.flagPairTerm a b i j) t,?_,?_,?_⟩
    · have it : Machine.iterations (Machine.visit 255) l true (Flat.names env.vars)
          [setBinder x p q r k [.mk (.bool a) i,.mk (.bool b) j]] =
          some (push l x.text none,x.text :: Flat.names env.vars,
            [⟨x.text,Extension.flagPairTerm a b i j,[]⟩]) := by
        have notEmpty : x.text ≠ "" := by intro eq; rw [eq] at ne; contradiction
        have values : Machine.visit 255 l true (Flat.names env.vars) none
            (.mk (.set [.mk (.bool a) i,.mk (.bool b) j]) r) =
            some (Extension.flagPairTerm a b i j) := by rfl
        simp [setBinder,Machine.iterations,values,valid,notEmpty,Machine.distinct,guard,
          Machine.hint,Machine.element,push] <;> rfl
      have read : Machine.visit 255 (push l x.text none) true (x.text :: Flat.names env.vars)
          (some .bool) e = some t := em.read
      unfold setBinder at it
      have locals : Machine.localBindings (Machine.visit 255) (push l x.text none) true
          (x.text :: Flat.names env.vars) [] =
          some (push l x.text none,x.text :: Flat.names env.vars,[]) := by rfl
      cases ex <;> rw [Machine.visit] <;>
      simp only [Mode.recv,beq_eq_false_iff_ne.mpr safe,Bool.false_eq_true,ite_false,it,
        bind,Option.bind_some,locals,read] <;> rfl
    · exact fun scope Φ => (quantResult (ex := ex) (p := p) (q := q) (r := r) (k := k)
        (m := m) (sp := sp) step em h).infer scope Φ
    · exact fun rel => quantResult (ex := ex) step em rel

end B1.V1.Actions.Rules
