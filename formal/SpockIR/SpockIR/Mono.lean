import SpockIR.Den

/-!
# Budget monotonicity of the evaluator

`evalF` and its companions recurse on a budget `n`. This file proves that the budget only
ever answers with a budget error: a result that is not one is the result at every larger
budget (`evalF_mono`, `evalsF_mono`, `domainF_mono`, `quantF_mono`, `combosF_mono`,
`collect_outsF_mono`, `firstOk_outsF_mono`).

There are two budget errors, not one (both are `limit`, inconclusive; a type that contains
itself gives `typeBudgetErr` at every budget, so a budget error is not always the budget's
doing): `budgetErr` (`evalF` at budget `0`) and `typeBudgetErr`
(`typeVals` at budget `0`, reached from a type domain with the evaluator's budget). With
`budgetErr` alone the statement is false (`domainF_not_mono_budgetErr`).

The proof is one induction on the budget (`monoAt`), on two orders:

* `Le r r'` on results: `r` is a budget error, or `r = r'`;
* `OExt xs ys` preserves the prefix before a budget error (`OLe`) and every successful
  outcome, even after that error. The prefix suffices for `collect` and `firstOk`. The
  second part lifts individual runs of a callee to the top-level budget.

Both are kept by every construct of the evaluator (`Le.bind`, `Le.forIn`, `Le.mapM`, ...) and
of the denotation (`stepD_le`: a pointwise larger `Sem` gives a larger program).

`call_sem_yield` transports each successful event to a run of the callee's own
top-level program. On clean exhaustion `call_sem_ok` gives both directions.
-/

namespace SpockIR

open Composed


/-- The errors that only say the budget ran out. -/
def Err.isBudget (e : Err) : Prop := e = budgetErr ∨ e = typeBudgetErr

/-- A result that is a budget error. -/
def Budget {α : Type} (r : M α) : Prop := ∃ e, e.isBudget ∧ r = .error e

theorem budget_iff {α : Type} {r : M α} :
    Budget r ↔ r = .error budgetErr ∨ r = .error typeBudgetErr :=
  ⟨fun ⟨_, he, hr⟩ => he.elim (fun h => Or.inl (h ▸ hr)) (fun h => Or.inr (h ▸ hr)),
   fun h => h.elim (fun h => ⟨_, Or.inl rfl, h⟩) (fun h => ⟨_, Or.inr rfl, h⟩)⟩

theorem not_budget_ok {α : Type} {a : α} : ¬ Budget (.ok a : M α) :=
  fun ⟨_, _, h⟩ => by cases h

/-- `r'` is `r`, unless `r` is a budget error. -/
def Le {α : Type} (r r' : M α) : Prop := Budget r ∨ r = r'

theorem Le.refl {α : Type} (r : M α) : Le r r := Or.inr rfl

theorem Le.budget {α : Type} {e : Err} (r' : M α) (h : e.isBudget) : Le (.error e) r' :=
  Or.inl ⟨e, h, rfl⟩

theorem Le.bind {α β : Type} {m m' : M α} {k k' : α → M β} (h : Le m m')
    (hk : ∀ a, Le (k a) (k' a)) : Le (m >>= k) (m' >>= k') := by
  rcases h with ⟨e, he, rfl⟩ | rfl
  · exact Or.inl ⟨e, he, rfl⟩
  · cases m with
    | error e => exact Or.inr rfl
    | ok a => exact hk a

theorem Le.forIn {α β : Type} {f g : α → β → M (ForInStep β)}
    (h : ∀ a b, Le (f a b) (g a b)) (l : List α) (b : β) : Le (forIn l b f) (forIn l b g) := by
  induction l generalizing b with
  | nil => exact Or.inr rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine Le.bind (h a b) fun r => ?_
    cases r with
    | done b => exact Or.inr rfl
    | yield b => exact ih b

theorem Le.mapM {α β : Type} {f g : α → M β} (h : ∀ a, Le (f a) (g a)) (l : List α) :
    Le (l.mapM f) (l.mapM g) := by
  induction l with
  | nil => exact Or.inr rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact Le.bind (h a) fun _ => Le.bind ih fun _ => Le.refl _

theorem Le.findM {α : Type} {f g : α → M Bool} (h : ∀ a, Le (f a) (g a)) (l : List α) :
    Le (l.findM? f) (l.findM? g) := by
  induction l with
  | nil => exact Or.inr rfl
  | cons a l ih =>
    simp only [List.findM?]
    refine Le.bind (h a) fun b => ?_
    cases b with
    | true => exact Or.inr rfl
    | false => exact ih

/-- A function that passes budget errors on keeps the order (`Defined`). -/
theorem Le.app {α β : Type} {m m' : M α} (f : M α → M β)
    (hf : ∀ e, Err.isBudget e → f (.error e) = .error e) (h : Le m m') : Le (f m) (f m') := by
  rcases h with ⟨e, he, rfl⟩ | rfl
  · exact Or.inl ⟨e, he, hf e he⟩
  · exact Le.refl _

theorem Le.trans {α : Type} {a b c : M α} (h₁ : Le a b) (h₂ : Le b c) : Le a c := by
  rcases h₁ with h | rfl
  · exact Or.inl h
  · exact h₂

theorem Le.stable {α : Type} {r r' : M α} (h : Le r r') (hb : ¬ Budget r) : r' = r :=
  (h.resolve_left hb).symm

/-- One congruence step on a goal `Le x y` whose sides differ in the budget only. -/
macro "le_step" : tactic => `(tactic| first
  | (with_reducible exact Le.refl _)
  | (apply Le.bind)
  | (apply Le.forIn)
  | (apply Le.mapM)
  | (apply Le.findM)
  | (intro _)
  | (apply_assumption; done)
  | split)

theorem typeVals_le (c : Ctx) : ∀ (n : Nat) (t : TyId), Le (typeVals c n t) (typeVals c (n + 1) t)
  | 0, _ => Le.budget _ (Or.inr rfl)
  | n + 1, t => by
    have ih := typeVals_le c n
    rw [typeVals, typeVals]
    repeat' le_step

/-! ### Outcome lists -/

/-- `ys` is `xs`, unless `xs` has a budget-error outcome: then they agree before it. -/
def OLe {β : Type} (xs ys : List (Option (Out Val Err β))) : Prop :=
  xs = ys ∨ ∃ p e s rest ys', Err.isBudget e ∧ xs = p ++ some (.err e s) :: rest ∧ ys = p ++ ys'

theorem OLe.refl {β : Type} (xs : List (Option (Out Val Err β))) : OLe xs xs := Or.inl rfl

theorem OLe.trans {β : Type} {xs ys zs : List (Option (Out Val Err β))} (h₁ : OLe xs ys)
    (h₂ : OLe ys zs) : OLe xs zs := by
  rcases h₁ with rfl | ⟨p, e, s, rest, ys', he, rfl, rfl⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨q, e', s', rest', zs', he', h, rfl⟩
    · exact Or.inr ⟨p, e, s, rest, ys', he, rfl, rfl⟩
    · rcases List.append_eq_append_iff.1 h with ⟨a', rfl, _⟩ | ⟨c', rfl, hc⟩
      · exact Or.inr ⟨p, e, s, rest, a' ++ zs', he, rfl, by simp⟩
      · cases c' with
        | nil => exact Or.inr ⟨q, e, s, rest, zs', he, by simp, rfl⟩
        | cons o t =>
          simp only [List.cons_append, List.cons.injEq] at hc
          obtain ⟨rfl, _⟩ := hc
          exact Or.inr ⟨q, e', s', t ++ some (.err e s) :: rest, zs', he', by simp, rfl⟩

theorem OLe.flatMap {γ β : Type} {f g : γ → List (Option (Out Val Err β))}
    (h : ∀ x, OLe (f x) (g x)) (l : List γ) : OLe (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons x l ih =>
    simp only [List.flatMap_cons]
    rcases h x with hx | ⟨p, e, s, rest, ys', he, h1, h2⟩
    · rw [hx]
      rcases ih with h | ⟨p, e, s, rest, ys', he, h1, h2⟩
      · rw [h]; exact Or.inl rfl
      · exact Or.inr ⟨g x ++ p, e, s, rest, ys', he, by rw [h1, List.append_assoc],
          by rw [h2, List.append_assoc]⟩
    · exact Or.inr ⟨p, e, s, rest ++ l.flatMap f, ys' ++ l.flatMap g, he, by rw [h1]; simp,
        by rw [h2]; simp⟩

theorem OLe.collect {xs ys : Outs} (h : OLe xs ys) : Le (collect xs) (collect ys) := by
  rcases h with rfl | ⟨p, e, s, rest, ys', he, rfl, rfl⟩
  · exact Le.refl _
  · induction p with
    | nil => exact Or.inl ⟨e, he, rfl⟩
    | cons o p ih =>
      match o with
      | none => exact Or.inr rfl
      | some (.err _ _) => exact Or.inr rfl
      | some (.ok () s') => exact Le.bind ih fun _ => Le.refl _

theorem OLe.firstOk {xs ys : Outs} (h : OLe xs ys) : Le (firstOk xs) (firstOk ys) := by
  rcases h with rfl | ⟨p, e, s, rest, ys', he, rfl, rfl⟩
  · exact Le.refl _
  · match p with
    | [] => exact Or.inl ⟨e, he, rfl⟩
    | none :: _ => exact Or.inr rfl
    | some (.err _ _) :: _ => exact Or.inr rfl
    | some (.ok () _) :: _ => exact Or.inr rfl

/-- A larger budget also preserves successful runs beyond the first budget fault. -/
structure OExt (xs ys : Outs) : Prop where
  order : OLe xs ys
  success : ∀ v, some (.ok () v) ∈ xs → some (.ok () v) ∈ ys

theorem OExt.refl (xs : Outs) : OExt xs xs := ⟨OLe.refl _, fun _ h => h⟩

theorem OExt.trans {xs ys zs : Outs} (h : OExt xs ys) (h' : OExt ys zs) : OExt xs zs :=
  ⟨h.order.trans h'.order, fun v hv => h'.success v (h.success v hv)⟩

theorem OExt.budget {e : Err} (he : e.isBudget) (s : Val) (ys : Outs) :
    OExt [some (.err e s)] ys :=
  ⟨Or.inr ⟨[], e, s, [], ys, he, rfl, rfl⟩, by simp⟩

theorem OExt.flatMap {α : Type} {f g : α → Outs} (h : ∀ x, OExt (f x) (g x)) (l : List α) :
    OExt (l.flatMap f) (l.flatMap g) := by
  refine ⟨OLe.flatMap (fun x => (h x).order) l, ?_⟩
  intro v hv
  obtain ⟨x, hx, hv⟩ := List.mem_flatMap.mp hv
  exact List.mem_flatMap.mpr ⟨x, hx, (h x).success v hv⟩

/-! ### Programs -/

/-- The order of outcome lists, on programs, from every state. -/
def PLe (p q : Prog) : Prop := ∀ s, OExt (Act.eval 0 p s) (Act.eval 0 q s)

theorem PLe.refl (p : Prog) : PLe p p := fun _ => OExt.refl _

theorem PLe.lift {α : Type} {m m' : M α} {k k' : α → Prog} (hm : Le m m')
    (h : ∀ a, PLe (k a) (k' a)) : PLe (Prog.lift m k) (Prog.lift m' k') := by
  rcases hm with ⟨e, he, rfl⟩ | rfl
  · exact fun s => OExt.budget he s _
  · cases m with
    | error e => exact PLe.refl _
    | ok a => exact h a

theorem PLe.oneOf {α : Type} {xs : List α} {k k' : α → Prog} (h : ∀ a, PLe (k a) (k' a)) :
    PLe (Prog.oneOf xs k) (Prog.oneOf xs k') := by
  intro s
  rw [Prog.eval_oneOf, Prog.eval_oneOf]
  exact OExt.flatMap (fun a => h a s) xs

/-- First grow the continuations on the old inputs, then grow the input stream.
The changed suffix may begin only at a forwarded budget fault. -/
theorem PLe.forward {xs ys : Outs} {k k' : Val → Prog} (hx : OExt xs ys)
    (hk : ∀ v, PLe (k v) (k' v)) : PLe (Prog.forward xs k) (Prog.forward ys k') := by
  have hc : PLe (Prog.forward xs k) (Prog.forward xs k') := by
    apply PLe.oneOf
    rintro (_ | (⟨_, v⟩ | ⟨e, _⟩))
    · exact PLe.refl _
    · exact hk v
    · exact PLe.refl _
  intro s
  refine (hc s).trans ?_
  rw [Prog.forward, Prog.forward, Prog.eval_oneOf, Prog.eval_oneOf]
  constructor
  · rcases hx.order with rfl | ⟨p, e, t, rest, rest', he, rfl, rfl⟩
    · exact OLe.refl _
    · simp only [List.flatMap_append, List.flatMap_cons]
      exact Or.inr ⟨_, e, s, rest.flatMap (fun x => Act.eval 0 (Prog.resume k' x) s),
        _, he, rfl, rfl⟩
  · intro w hw
    obtain ⟨o, ho, hw⟩ := List.mem_flatMap.mp hw
    rcases o with _ | (⟨_, v⟩ | ⟨e, _⟩)
    · change some (.ok () w) ∈ ([some (.err _ _)] : Outs) at hw
      simp at hw
    · exact List.mem_flatMap.mpr ⟨_, hx.success v ho, hw⟩
    · change some (.ok () w) ∈ ([some (.err _ _)] : Outs) at hw
      simp at hw

theorem PLe.or {p p' q q' : Prog} (hp : PLe p p') (hq : PLe q q') :
    PLe (Prog.or p q) (Prog.or p' q') :=
  PLe.oneOf fun b => by cases b <;> assumption

/-- A pointwise larger meaning of expressions and calls. -/
structure SemLe (S S' : Sem) : Prop where
  eval : ∀ env e, Le (S.eval env e) (S'.eval env e)
  evals : ∀ env es, Le (S.evals env es) (S'.evals env es)
  domain : ∀ env d, Le (S.domain env d) (S'.domain env d)
  call : ∀ a vals, OExt (S.call a vals) (S'.call a vals)

mutual
theorem stepD_le {S S' : Sem} (h : SemLe S S') :
    ∀ (env : Env) (st : Step), PLe (stepD S env st) (stepD S' env st)
  | _, .yield _ => PLe.lift (h.eval _ _) fun _ => PLe.refl _
  | _, .stop => PLe.refl _
  | _, .let_ _ _ k => PLe.lift (h.eval _ _) fun _ => stepD_le h _ k
  | _, .oneOf _ _ k => PLe.lift (h.domain _ _) fun _ => PLe.oneOf fun _ => stepD_le h _ k
  | env, .any bs => anyD_le h env bs
  | env, .ite _ t f => PLe.lift (Le.bind (h.eval _ _) fun _ => Le.refl _) fun b => by
      cases b
      · exact stepD_le h env f
      · exact stepD_le h env t
  | env, .match_ _ arms => PLe.lift (h.eval _ _) fun v => armsD_le h env v arms
  | _, .bind _ _ _ k => PLe.lift (h.evals _ _) fun _ =>
      PLe.forward (h.call _ _) fun _ => stepD_le h _ k
  | _, .random _ _ _ => PLe.lift (h.domain _ _) fun _ =>
      PLe.lift (Le.mapM (fun _ => h.eval _ _) _) fun _ => PLe.refl _

theorem anyD_le {S S' : Sem} (h : SemLe S S') (env : Env) :
    ∀ bs : List Step, PLe (anyD S env bs) (anyD S' env bs)
  | [] => PLe.refl _
  | b :: bs => PLe.or (stepD_le h env b) (anyD_le h env bs)

theorem armsD_le {S S' : Sem} (h : SemLe S S') (env : Env) (v : Val) :
    ∀ arms : List (Pattern × Step), PLe (armsD S env v arms) (armsD S' env v arms)
  | [] => PLe.refl _
  | (p, k) :: arms => by
    show PLe (match matchPat p v env with
      | some env' => stepD S env' k
      | none => armsD S env v arms)
      (match matchPat p v env with
      | some env' => stepD S' env' k
      | none => armsD S' env v arms)
    split
    · exact stepD_le h _ k
    · exact armsD_le h env v arms
end

theorem actionD_le {S S' : Sem} (h : SemLe S S') (c : Ctx) (a : ActionId) (args : List Val) :
    PLe (actionD S c a args) (actionD S' c a args) := by
  unfold actionD
  split
  · exact PLe.refl _
  · split
    · exact PLe.refl _
    · exact stepD_le h _ _

/-- `combosF` respects its callback, at one budget. -/
theorem combosF_congr : ∀ (n : Nat) (c : Ctx) (fuel : Nat) (env : Env)
    (bs : List (LocalId × Domain)) {f f' : Env → M (List Val)}, (∀ env, Le (f env) (f' env)) →
    Le (combosF n c fuel env bs f) (combosF n c fuel env bs f')
  | 0, _, _, _, _, _, _, _ => by rw [combosF, combosF]; exact Le.refl _
  | _ + 1, _, _, env, [], _, _, hf => by rw [combosF, combosF]; exact hf env
  | n + 1, c, fuel, env, (l, d) :: rest, f, f', hf => by
    have ih := fun env => combosF_congr n c fuel env rest hf
    rw [combosF, combosF]
    repeat' le_step

/-! ### One budget step -/

/-- Everything at budget `n + 1` is above its value at budget `n`. -/
structure MonoAt (n : Nat) : Prop where
  eval : ∀ c fuel env e, Le (evalF n c fuel env e) (evalF (n + 1) c fuel env e)
  evals : ∀ c fuel env es, Le (evalsF n c fuel env es) (evalsF (n + 1) c fuel env es)
  domain : ∀ c fuel env d, Le (domainF n c fuel env d) (domainF (n + 1) c fuel env d)
  quant : ∀ c fuel env ex bs body,
    Le (quantF n c fuel env ex bs body) (quantF (n + 1) c fuel env ex bs body)
  combos : ∀ c fuel env bs f f', (∀ env, Le (f env) (f' env)) →
    Le (combosF n c fuel env bs f) (combosF (n + 1) c fuel env bs f')
  outs : ∀ c fuel a args, OExt (outsF n c fuel a args) (outsF (n + 1) c fuel a args)

theorem semAt_le {n : Nat} (ih : MonoAt n) (c : Ctx) (fuel : Nat) :
    SemLe (semAt n c fuel) (semAt (n + 1) c fuel) :=
  ⟨ih.eval c fuel, ih.evals c fuel, ih.domain c fuel, ih.outs c fuel⟩

theorem monoAt_zero : MonoAt 0 := by
  refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ _ _ => ?_,
    fun _ _ _ _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩
  · rw [evalF]; exact Le.budget _ (Or.inl rfl)
  · rw [evalsF]; exact Le.budget _ (Or.inl rfl)
  · rw [domainF]; exact Le.budget _ (Or.inl rfl)
  · rw [quantF]; exact Le.budget _ (Or.inl rfl)
  · rw [combosF]; exact Le.budget _ (Or.inl rfl)
  · rw [outsF]; exact OExt.budget (Or.inl rfl) default _

theorem monoAt_succ {n : Nat} (ih : MonoAt n) : MonoAt (n + 1) := by
  have ihE := ih.eval
  have ihEs := ih.evals
  have ihD := ih.domain
  have ihQ := ih.quant
  have ihF : ∀ c fuel a args, Le (firstOk (outsF n c fuel a args))
      (firstOk (outsF (n + 1) c fuel a args)) := fun c fuel a args => (ih.outs c fuel a args).order.firstOk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c fuel env e
    cases e with
    | mk kind info =>
      have ihC : ∀ c fuel env bs f f', (∀ env, Le (f env) (f' env)) →
        Le (combosF n c fuel env bs f) (combosF (n + 1) c fuel env bs f') := ih.combos
      have e1 := evalF.eq_def (n + 1) c fuel env (.mk kind info)
      have e2 := evalF.eq_def (n + 1 + 1) c fuel env (.mk kind info)
      dsimp only at e1 e2
      rw [e1, e2]
      clear e1 e2
      split
      all_goals first
        | exact Le.app (fun r : M Val => match r with
            | .ok v => pure v
            | .error (.undefined _) => pure (.bool false)
            | .error e => throw e)
            (fun e he => by rcases he with rfl | rfl <;> rfl) (ihE _ _ _ _)
        | repeat' (first | le_step | apply ihC)
  · intro c fuel env es
    rw [evalsF, evalsF]
    repeat' le_step
  · intro c fuel env d
    cases d with
    | set e => rw [domainF, domainF]; repeat' le_step
    | type t => rw [domainF, domainF]; exact typeVals_le c _ t
    | seq e => rw [domainF, domainF]; repeat' le_step
  · intro c fuel env ex bs body
    cases bs with
    | nil => rw [quantF, quantF]; repeat' le_step
    | cons b rest => obtain ⟨l, d⟩ := b; rw [quantF, quantF]; repeat' le_step
  · intro c fuel env bs f f' hf
    have ihC := fun c fuel env bs => ih.combos c fuel env bs f f' hf
    cases bs with
    | nil => rw [combosF, combosF]; exact hf env
    | cons b rest => obtain ⟨l, d⟩ := b; rw [combosF, combosF]; repeat' le_step
  · intro c fuel a args
    rw [outsF_succ, outsF_succ]
    exact actionD_le (semAt_le ih c fuel) c a args default

theorem monoAt : ∀ n, MonoAt n
  | 0 => monoAt_zero
  | n + 1 => monoAt_succ (monoAt n)

/-! ### Any two budgets -/

theorem le_of_step {α : Type} {f : Nat → M α} (h : ∀ n, Le (f n) (f (n + 1))) {n m : Nat}
    (hnm : n ≤ m) : Le (f n) (f m) := by
  induction hnm with
  | refl => exact Le.refl _
  | step _ ih => exact ih.trans (h _)

section mono
variable {n m : Nat} (h : n ≤ m) (c : Ctx) (fuel : Nat) (env : Env)
include h

theorem evalF_le (e : Expr) : Le (evalF n c fuel env e) (evalF m c fuel env e) :=
  le_of_step (f := fun k => evalF k c fuel env e) (fun k => (monoAt k).eval c fuel env e) h

theorem evalsF_le (es : List Expr) : Le (evalsF n c fuel env es) (evalsF m c fuel env es) :=
  le_of_step (f := fun k => evalsF k c fuel env es) (fun k => (monoAt k).evals c fuel env es) h

theorem domainF_le (d : Domain) : Le (domainF n c fuel env d) (domainF m c fuel env d) :=
  le_of_step (f := fun k => domainF k c fuel env d) (fun k => (monoAt k).domain c fuel env d) h

theorem quantF_le (ex : Bool) (bs : List (LocalId × Domain)) (body : Expr) :
    Le (quantF n c fuel env ex bs body) (quantF m c fuel env ex bs body) :=
  le_of_step (f := fun k => quantF k c fuel env ex bs body)
    (fun k => (monoAt k).quant c fuel env ex bs body) h

theorem combosF_le (bs : List (LocalId × Domain)) {f f' : Env → M (List Val)}
    (hf : ∀ env, Le (f env) (f' env)) :
    Le (combosF n c fuel env bs f) (combosF m c fuel env bs f') :=
  (le_of_step (f := fun k => combosF k c fuel env bs f)
    (fun k => (monoAt k).combos c fuel env bs f f fun _ => Le.refl _) h).trans
    (combosF_congr m c fuel env bs hf)

theorem outsF_ext (a : ActionId) (args : List Val) :
    OExt (outsF n c fuel a args) (outsF m c fuel a args) := by
  induction h with
  | refl => exact OExt.refl _
  | step _ ih => exact ih.trans ((monoAt _).outs c fuel a args)

theorem outsF_le (a : ActionId) (args : List Val) :
    OLe (outsF n c fuel a args) (outsF m c fuel a args) :=
  (outsF_ext h c fuel a args).order

/-- **Budget monotonicity of `evalF`**: a result that is not a budget error is the result at
every larger budget. -/
theorem evalF_mono {e : Expr} {r : M Val} (hr : evalF n c fuel env e = r) (hb : ¬ Budget r) :
    evalF m c fuel env e = r := by
  subst hr; exact (evalF_le h c fuel env e).stable hb

theorem evalsF_mono {es : List Expr} {r : M (List Val)} (hr : evalsF n c fuel env es = r)
    (hb : ¬ Budget r) : evalsF m c fuel env es = r := by
  subst hr; exact (evalsF_le h c fuel env es).stable hb

theorem domainF_mono {d : Domain} {r : M (List Val)} (hr : domainF n c fuel env d = r)
    (hb : ¬ Budget r) : domainF m c fuel env d = r := by
  subst hr; exact (domainF_le h c fuel env d).stable hb

theorem quantF_mono {ex : Bool} {bs : List (LocalId × Domain)} {body : Expr} {r : M Bool}
    (hr : quantF n c fuel env ex bs body = r) (hb : ¬ Budget r) :
    quantF m c fuel env ex bs body = r := by
  subst hr; exact (quantF_le h c fuel env ex bs body).stable hb

/-- For `combosF` the callback may grow too: `f'` agrees with `f` wherever `f` is not a
budget error (take `f' = f` and `Le.refl` for one callback). -/
theorem combosF_mono {bs : List (LocalId × Domain)} {f f' : Env → M (List Val)}
    (hf : ∀ env, Le (f env) (f' env)) {r : M (List Val)}
    (hr : combosF n c fuel env bs f = r) (hb : ¬ Budget r) :
    combosF m c fuel env bs f' = r := by
  subst hr; exact (combosF_le h c fuel env bs hf).stable hb

theorem collect_outsF_mono {a : ActionId} {args : List Val} {r : M (List Val)}
    (hr : collect (outsF n c fuel a args) = r) (hb : ¬ Budget r) :
    collect (outsF m c fuel a args) = r := by
  subst hr; exact (outsF_le h c fuel a args).collect.stable hb

theorem firstOk_outsF_mono {a : ActionId} {args : List Val} {r : M Bool}
    (hr : firstOk (outsF n c fuel a args) = r) (hb : ¬ Budget r) :
    firstOk (outsF m c fuel a args) = r := by
  subst hr; exact (outsF_le h c fuel a args).firstOk.stable hb

end mono

/-! ### The literal statement is false

With `budgetErr` as the only budget error, monotonicity fails: a type domain reaches
`typeVals`, whose own budget error has another message. -/

/-- A context whose type `1` is the tuple `(Bool)`. -/
def counterCtx : Ctx where
  prog :=
    { tys := #[.bool, .tuple [0]], types := #[], consts := #[], fns := #[], actions := #[],
      state := 0,
      model :=
        { name := "", init := 0, next := 0, hidden := [], log := none, assumptions := [],
          invariants := [], inductive_ := [], stepProperties := [], constraints := [],
          stepConstraints := [], properties := .null, fairness := .null, symmetry := [],
          view := none, deadlock := false, terminal := none, fair := [], refinements := [] } }
  consts := #[]

/-- At budget `1` the domain of type `1` is an error that is not `budgetErr`; at budget `2` it
is a value. So "not `.error budgetErr`" does not make a result stable; the same holds of
`evalF`, `evalsF`, `quantF`, `combosF` and `outsF`, which reach `domainF`. -/
theorem domainF_not_mono_budgetErr (fuel : Nat) (env : Env) :
    domainF 1 counterCtx fuel env (.type 1) = .error typeBudgetErr ∧
    (.error typeBudgetErr : M (List Val)) ≠ .error budgetErr ∧
    domainF 2 counterCtx fuel env (.type 1) = .ok [.tuple [.bool false], .tuple [.bool true]] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [domainF]
    simp [typeVals, counterCtx, typeBudgetErr, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw]
  · simp [typeBudgetErr, budgetErr]
  · rw [domainF]
    simp [typeVals, counterCtx, product, bind, Except.bind, pure, Except.pure]

/-! ### A `bind` step's callee is the callee's top-level program -/

/-- Every yield is a run of the top-level callee, even if collection would fail.
The call is read one budget down, so prefix agreement alone would not suffice. -/
theorem call_sem_yield {c : Ctx} {fuel : Nat} {a : ActionId} {vals : List Val} {v : Val}
    (h : some (.ok () v) ∈ (sem c fuel).call a vals) :
    (actionProg c fuel a vals).Run default (.ok () v) := by
  have hv := (outsF_ext (Nat.le_succ (budget - 1)) c fuel a vals).success v h
  rw [outsF_succ] at hv
  exact (mem_outs_iff (img_actionD _ _ _ _) _).mp hv

/-- On clean collection the converse holds too. -/
theorem call_sem_ok {c : Ctx} {fuel : Nat} {a : ActionId} {vals succs : List Val}
    (h : collect ((sem c fuel).call a vals) = .ok succs) :
    ∀ s, s ∈ succs ↔ (actionProg c fuel a vals).Run default (.ok () s) := by
  have h1 : collect (outsF (budget - 1) c fuel a vals) = .ok succs := h
  have h2 := collect_outsF_mono (Nat.le_succ (budget - 1)) c fuel h1 not_budget_ok
  rw [outsF_succ] at h2
  exact (collect_outs_ok (img_actionD _ _ _ _) h2).2.2

/-- `run_stepD_bind` at the top level, against the callee's program: a `bind` step runs the
continuation from a state in which a run of `actionProg` of the callee ends well. -/
theorem run_stepD_bind_actionProg {c : Ctx} {fuel : Nat} {env : Env} {s : Val}
    {o : Out Val Err Unit} {l : LocalId} {a : ActionId} {args : List Expr} {k : Step}
    {vals succs : List Val} (hv : (sem c fuel).evals env args = .ok vals)
    (hc : collect ((sem c fuel).call a vals) = .ok succs) :
    (stepD (sem c fuel) env (.bind l a args k)).Run s o ↔
      ∃ s', (actionProg c fuel a vals).Run default (.ok () s') ∧
        (stepD (sem c fuel) (env.put l s') k).Run s o := by
  rw [run_stepD_bind hv hc]
  exact ⟨fun ⟨s', hs, hr⟩ => ⟨s', (call_sem_ok hc s').1 hs, hr⟩,
    fun ⟨s', hs, hr⟩ => ⟨s', (call_sem_ok hc s').2 hs, hr⟩⟩

/-- `enabled a args`, evaluated at the top level, says whether a run of the callee's own
program ends well. -/
theorem enabled_actionProg {c : Ctx} {fuel : Nat} {env : Env} {a : ActionId} {args : List Expr}
    {info} {b : Bool} {vals : List Val}
    (hv : (sem c fuel).evals env args = .ok vals)
    (h : eval c fuel env (.mk (.enabled a args) info) = .ok (.bool b)) :
    b = true ↔ ∃ s, (actionProg c fuel a vals).Run default (.ok () s) := by
  have hb : budget = (budget - 1) + 1 := by decide
  unfold eval at h
  rw [hb, evalF] at h
  have hv' : evalsF (budget - 1) c fuel env args = .ok vals := hv
  simp only [hv', bind, Except.bind] at h
  cases hf : firstOk (outsF (budget - 1) c fuel a vals) with
  | error e => rw [hf] at h; cases h
  | ok b' =>
    rw [hf] at h
    have : b' = b := by simpa [pure, Except.pure] using h
    subst this
    have h2 := firstOk_outsF_mono (Nat.le_succ (budget - 1)) c fuel hf not_budget_ok
    rw [outsF_succ] at h2
    exact firstOk_outs (img_actionD _ _ _ _) h2

/-- An error a `bind` step's callee returns, other than a budget error, is the error of a
failing run of the callee's own program. -/
theorem call_sem_error {c : Ctx} {fuel : Nat} {a : ActionId} {vals : List Val} {e : Err}
    (h : collect ((sem c fuel).call a vals) = .error e) (hb : ¬ e.isBudget) :
    ∃ s, (actionProg c fuel a vals).Run default (.err e s) := by
  have h1 : collect (outsF (budget - 1) c fuel a vals) = .error e := h
  have h2 := collect_outsF_mono (Nat.le_succ (budget - 1)) c fuel h1
    (fun ⟨e', he', heq⟩ => hb (by cases heq; exact he'))
  rw [outsF_succ] at h2
  exact collect_outs_error (img_actionD _ _ _ _) h2


end SpockIR
