import NumberLoad
import NumberLoss
import SourceStatementV11
import V11Quote
import CanonicalQuote

/-!
# A constant as a variable: the reader's part as one command

`number_read p "graph.json" "model" "X" lo hi` takes the graph, model, constant and requested interval. It declares:

- `p.graph`, the graph as it is in the file, and `p.owner`, the model that gives `X` its value;
- `p.lifted`, one program for all values, and `p.program n`, the program for the value `n`;
- `p.lifts`: `p.lifted` at `n` is `p.program n`, for every integer `n`;
- `p.reads`: today's reader `readC` gives `p.program n` for the graph with the number `n`, for each requested literal, if the
  assumptions hold and `init` runs;
- `p.described`: the claim describes the source in the same way for every `n`.

So what is left to prove mentions neither the source nor a value.

The lifted program is found by running the reader with the constant as a local. A wrong guess fails in the kernel. That is what
happens to a model whose program has another shape for other numbers, such as one where a type has the constant as a bound.
-/

namespace F0.V11.Number
open Surface NumberStatementV11 SourceStatementV11
open SourceDraft (Setting Scope)
open F0.Loading (Pending)
open SourceSem (Failure)

/-! ## The reader for one number -/

/-- The value of the only one with this name. -/
def oneGiven (x : String) : List Given → Option Expr
  | [] => none
  | g :: gs => if g.name == x then if gs.all (fun g => !(g.name == x)) then some g.value else none else oneGiven x gs

theorem oneGiven_gives {x n s} : ∀ {gs}, oneGiven x gs = some (.mk (.int n) s) → Gives x n gs
  | [], h => by cases h
  | g :: gs, h => by
    unfold oneGiven at h
    intro g' m named
    split at h
    · split at h <;> try contradiction
      rename_i others
      injection h with same
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨s, same⟩
      · have := List.all_eq_true.mp others g' m
        rw [named] at this
        cases this
    · rename_i other
      rcases List.mem_cons.mp m with rfl | m
      · exact absurd named other
      · exact oneGiven_gives h g' m named

def idents (g : Graph) (m : String) : Bool :=
  let paths := g.files.map (·.path)
  paths.contains g.entry && distinct paths && g.models.contains m && distinct g.models

theorem literal_is {n v} : ∃ s, literal n v = .mk (.int n) s := by cases v; exact ⟨_, rfl⟩

theorem read_number {g : Graph} {m x : String} {n : Int} {v : Expr} {plan y all model gs env defs P init asms vs}
    (low : 0 ≤ n) (high : n ≤ highest true 64) (named : idents g m = true) (h0 : prepare g m = .ok (plan, []))
    (h1 : SourceSem.entryItems plan.view.graph = .ok (y, all))
    (sorted : orderedFiles plan.source = .ok ())
    (h2 : SourceSem.itemsRead (all.filter (!isTest ·)) = .ok ())
    (h3 : SourceSem.selectModel m (all.filter (!isTest ·)) = .ok model)
    (h4 : SourceSem.entriesRead ((entriesOf model).filter (!isTerminal ·)) = .ok ())
    (given_ : givens (all.filter (!isTest ·)) (entriesOf model) = .ok gs)
    (one : oneGiven x gs = some (literal n v))
    (h5 : environmentK x n (all.filter (!isTest ·)) (entriesOf model) = .ok (gs, env))
    (h6 : defsOf env = .ok defs) (h7 : constBounds defs gs env.consts = .ok ())
    (h8 : front plan [] (entriesOf model) env defs = .ok (P, init, asms, []))
    (assumed : assumptions P.prog 0 asms = .ok ())
    (start : run P.prog budget [] (.call init []) = .done vs false) (some_ : vs ≠ []) :
    readC g m = .ok ⟨{ P with starts := compact vs }, []⟩ := by
  obtain ⟨s, lit⟩ := literal_is (n := n) (v := v)
  rw [lit] at one
  rw [environment_known low high given_ (oneGiven_gives one)] at h5
  have loaded : loadWith plan m [] = .ok ({ P with starts := compact vs }, []) := by
    rw [load_parts h1 sorted h2 h3 h4 h5 h6 h7, h8]
    change launch P init asms [] = _
    unfold launch
    rw [assumed]
    change (match run P.prog budget [] (.call init []) with
      | .gap g => Load.gap g
      | .done _ true => .stop .initFault
      | .done [] false => .stop .emptyStart
      | .done vs false => .ok ({ P with starts := compact vs }, [])) = _
    rw [start]
    cases vs with
    | nil => exact absurd rfl some_
    | cons => rfl
  unfold readC
  unfold idents at named
  simp only [named, Bool.not_true, Bool.false_eq_true, ite_false, h0]
  rw [show ([] : List Filter).map (fun f => (f.kind, f.name)) = [] from rfl, loaded]
  rfl

/-! ## What the command declares -/

/-- What today's reader makes of the graph with each requested literal. -/
def ReadsAs (g : Graph) (m o x : String) (lo hi : Int) (P : Int → Program) (init : Nat) (asms : List Nat) : Prop :=
  ∀ n, lo ≤ n → n ≤ hi → 0 ≤ n → n ≤ highest true 64 → assumptions (P n).prog 0 asms = .ok () →
    ∀ vs, run (P n).prog budget [] (.call init []) = .done vs false → vs ≠ [] →
      readC (withNumber g o x n) m = .ok ⟨{ P n with starts := compact vs }, []⟩

def LiftsTo (l : Lifted) (P : Int → Program) : Prop := ∀ n, l.at n = some (P n)

def DescribedAs (g : Graph) (m o x : String) (scope : Scope) (pending : List Pending) (coverage : F0.Canonical.Coverage) : Prop :=
  ∀ n, describes (withNumber g o x n) m scope [] coverage = true ∧ pendingOf (withNumber g o x n) m = pending

/-- The domain has a number, and a literal can be each of its numbers. -/
def domainOk (lo hi : Int) : Bool := ile 0 lo && (ile lo hi && ile hi (highest true 64))

theorem domainOk_iff {lo hi} (h : domainOk lo hi = true) : 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ highest true 64 := by
  simp only [domainOk, Bool.and_eq_true, Sym.ile_iff] at h
  exact h

/-! ## The two claims -/

/-- What `claim` says of the source, without an outcome. `StartFreeV11` has the same, and is not a part of this library. -/
theorem describes_sound {g m scope constraints coverage} (d : describes g m scope constraints coverage = true) :
    ∃ plan fs, Describes g m scope constraints (pendingOf g m) plan fs ∧ coverageOf plan = coverage := by
  unfold describes at d
  split at d
  · cases d
  rename_i plan fs p
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', List.isEmpty_iff] at d
  obtain ⟨⟨⟨om, ks⟩, cov⟩, all⟩ := d
  have open_ : pendingOf g m = plan.pending := by simp only [pendingOf, p]
  refine ⟨plan, fs, ⟨p, prepare_source p, om, open_, ks, ?_⟩, cov⟩
  rintro rfl
  obtain ⟨ex, pe⟩ : plan.view.metadata.excluded = [] ∧ plan.pending = [] := by
    rcases all with h | h
    · cases h
    · exact h
  exact ⟨by simp only [coverageOf, ex, pe, List.map_nil], open_.trans pe, plan_view p ex⟩

section
variable {g : Graph} {m o x : String} {l : Lifted} {P : Int → Program} {lo hi : Int} {scope : Scope} {pending : List Pending}
  {coverage : F0.Canonical.Coverage} {v : Expr}

theorem untyped {n : Int} (plain : l.types = none) : l.typed n := by
  unfold Lifted.typed
  rw [plain]
  trivial

/-- A program that the reader gives for a number has the claim's outcome if its runs have it. -/
theorem claim_of {n : Int} {out} (dom : domainOk lo hi = true) (low : lo ≤ n) (high : n ≤ hi) (shaped : l.shaped = true)
    (assumed : l.assumed lo hi = true) (reads : ReadsAs g m o x lo hi P l.init l.asms) (lifts : LiftsTo l P)
    (described : DescribedAs g m o x scope pending coverage) (covers : l.base.scope = coverage)
    (runs : ∃ vs, run (P n).prog budget [] (.call l.init []) = .done vs false ∧ vs ≠ [] ∧
      match out with
      | .safe => Context.Safe ⟨{ P n with starts := compact vs }, []⟩
      | .violation tr f => Context.Violation ⟨{ P n with starts := compact vs }, []⟩ tr f) :
    Claim (withNumber g o x n) m scope [] pending out := by
  obtain ⟨zero, _, top⟩ := domainOk_iff dom
  obtain ⟨vs, start, some_, ok⟩ := runs
  have read := reads n low high (Int.le_trans zero low) (Int.le_trans high top) (assumed_sound assumed shaped (lifts n) low high) vs
    start some_
  obtain ⟨d, rfl⟩ := described n
  obtain ⟨plan, fs, d, covered⟩ := describes_sound d
  have same : (P n).scope = coverageOf plan := by
    obtain ⟨q, e, _⟩ := at_drops (lifts n)
    rw [e, covered]; exact covers
  refine ⟨plan, fs, d, ?_⟩
  cases out with
  | safe => exact ⟨_, ⟨read, same⟩, ok⟩
  | violation => exact ⟨_, ⟨read, same⟩, ok⟩

theorem safe_claim {h : Sym.Hint} {frames pieces t} (dom : domainOk lo hi = true) (owned : ownerOf g m x = some o)
    (once : values g o x = [v]) (reads : ReadsAs g m o x lo hi P l.init l.asms) (lifts : LiftsTo l P)
    (described : DescribedAs g m o x scope pending coverage) (covers : l.base.scope = coverage) (shaped : l.shaped = true)
    (plain : l.types = none) (assumed : l.assumed lo hi = true) (starts : startChecks l h hi frames lo pieces = true)
    (body : Sym.stepCheck l.wrapped h t = true) : NumberClaim g m o x lo hi scope [] pending fun _ => .safe where
  natural := (domainOk_iff dom).1
  inhabited := (domainOk_iff dom).2.1
  owned := owned
  once := ⟨v, once⟩
  every n low high := by
    obtain ⟨_, _, _, _, _, a, b, piece⟩ := starts_cover high low starts
    exact claim_of dom low high shaped assumed reads lifts described covers
      (safe_at shaped piece body a b (lifts n) (untyped plain))

theorem loss_claim {tr : List Sym.Sv} {f : Failure} {t : Sym.Case Unit} (dom : domainOk lo hi = true)
    (owned : ownerOf g m x = some o) (once : values g o x = [v]) (reads : ReadsAs g m o x lo hi P l.init l.asms)
    (lifts : LiftsTo l P) (described : DescribedAs g m o x scope pending coverage) (covers : l.base.scope = coverage)
    (shaped : l.shaped = true) (plain : l.types = none) (assumed : l.assumed lo hi = true) (lost : lossCheck l lo hi tr f t = true) :
    NumberClaim g m o x lo hi scope [] pending fun n => .violation (statesAt tr n) f where
  natural := (domainOk_iff dom).1
  inhabited := (domainOk_iff dom).2.1
  owned := owned
  once := ⟨v, once⟩
  every n low high := claim_of dom low high shaped assumed reads lifts described covers
    (fails_at shaped lost low high (lifts n) (untyped plain))

end

/-! ## Finding the lifted program

Nothing here is trusted. -/

/-- Stands for the number while the reader runs. -/
def marker : Int := 7130582946013377

partial def marked : V → Bool
  | .int z => z == marker
  | .con _ vs | .list vs => vs.any marked
  | _ => false

/-- The value with a local for the number. -/
partial def raised (d : Nat) (v : V) : Core :=
  if !marked v then .lit v else match v with
  | .con i vs => .con i (vs.map (raised d))
  | .list vs => .list (vs.map (raised d))
  | _ => .var d

mutual
partial def raiseC (d : Nat) : Core → Core
  | .lit v => raised d v
  | .op o es => .op o (es.map (raiseC d))
  | .con i es => .con i (es.map (raiseC d))
  | .list es => .list (es.map (raiseC d))
  | .ite a b c => .ite (raiseC d a) (raiseC d b) (raiseC d c)
  | .let_ a b => .let_ (raiseC d a) (raiseC (d + 1) b)
  | .call f es => .call f (.var d :: es.map (raiseC d))
  | .all a b => .all (raiseC d a) (raiseC (d + 1) b)
  | .exists_ a b => .exists_ (raiseC d a) (raiseC (d + 1) b)
  | .choose a b => .choose (raiseC d a) (raiseC (d + 1) b)
  | .collect a b => .collect (raiseC d a) (raiseC (d + 1) b)
  | .match_ e arms => .match_ (raiseC d e) (arms.map fun (p, c, b) =>
      let d := d + (binds patDepth p).getD 0
      (p, c.map (raiseC d), raiseC d b))
  | .store t e => .store t (raiseC d e)
  | .enabled a => .enabled (raiseA d a)
  | e => e
partial def raiseA (d : Nat) : Act → Act
  | .ret e => .ret (raiseC d e)
  | .require e a => .require (raiseC d e) (raiseA d a)
  | .let_ e a => .let_ (raiseC d e) (raiseA (d + 1) a)
  | .ite e a b => .ite (raiseC d e) (raiseA d a) (raiseA d b)
  | .any e a => .any (raiseC d e) (raiseA (d + 1) a)
  | .arms as => .arms (as.map (raiseA d))
  | .call f es => .call f (.var d :: es.map (raiseC d))
  | .bind a b => .bind (raiseA d a) (raiseA (d + 1) b)
  | .match_ part e arms => .match_ part (raiseC d e) (arms.map fun (p, c, b) =>
      let d := d + (binds patDepth p).getD 0
      (p, c.map (raiseC d), raiseA d b))
  | .unused => .unused
end

/-- The reader's `compileFn` and `compileAct`, with the constant as the last local. So nothing is computed with it. With `bounds` a type
may still name it, and then it has the marker. A local comes before a constant, so no expression has the marker. -/
def compiled (env : Env) (bounds : Bool) (x : String) (t : Ty) (c : Callable) : M (Core ⊕ Act) := do
  let env := { scopeOf env c with consts := env.consts.filter (bounds || ·.1 != x) }
  let ls := (← parameters env c) ++ [(x, t)]
  let r := elaborator elabFuel env
  let u ← typeOf env depth c.item.ret
  match c.item.kind with
  | .action => .inr <$> r.act ls u (.mk (.block c.item.body) c.item.span)
  | .fn => .inl <$> r.check ls u (functionBody env u c.item)

def raiseProg (env : Env) (bounds : Bool) (x : String) (ar : Arity) (p : Prog) : M Prog := do
  let some (_, t, _) := env.consts.find? (·.1 == x) | throw (.name x)
  let funcs ← ((env.funcs.zip ar.funcs).zip p.funcs).mapM fun ((c, d), e) => match e with
    | .unused => pure Core.unused
    | _ => do match ← compiled env bounds x t c with
      | .inl e => pure (raiseC d e)
      | .inr _ => throw (.frame "function")
  let acts ← ((env.acts.zip ar.acts).zip p.acts).mapM fun ((c, d), a) => match a with
    | .unused => pure Act.unused
    | _ => do match ← compiled env bounds x t c with
      | .inr a => pure (raiseA d a)
      | .inl _ => throw (.frame "action")
  pure { funcs, acts, defs := p.defs }

def arityOf (env : Env) : Arity :=
  let count := fun (c : Callable) => c.item.params.length + if c.item.selfParam.isSome then 1 else 0
  ⟨env.funcs.map count, env.acts.map count⟩

/-- What the reader makes of a graph with the marker, up to the assumptions. -/
structure Parts where
  plan : Loading.Plan
  env : Env
  program : Program
  init : Nat
  asms : List Nat
  /-- The functions that were asked for beside those of the settings. -/
  more : List Nat

private def sayGap : SourceSem.Gap → String
  | .construct r s => s!"{r} at {s.lo}"
  | .frame w => w
  | .name x => s!"unknown name {x}"
  | .fuel => "fuel"

private def ofM {α} (what : String) : M α → Except String α
  | .ok a => .ok a
  | .error g => .error s!"{what}: {sayGap g}"

private def ofLoad {α} (what : String) : Load α → Except String α
  | .ok a => .ok a
  | .gap g => .error s!"{what}: {sayGap g}"
  | .stop _ => .error s!"{what}: the model does not start"

/-- With `asked` the model is read with this list for its invariants. -/
def partsOf (g : Graph) (m : String) (asked : Option Expr := none) (extra : List (FilterKind × String) := []) : Except String Parts := do
  let (plan, filters) ← prepare g m
  unless filters.isEmpty do throw "a model with constraints is not covered"
  let (_, all) ← ofM "items" (ofRes (SourceSem.entryItems plan.view.graph))
  let items := all.filter (!isTest ·)
  let model ← ofM "model" (ofRes (SourceSem.selectModel m items))
  let es := entriesOf model
  let (_, env) ← ofLoad "environment" (environment items es)
  let defs ← ofM "constructors" (defsOf env)
  let es := match asked with
    | some e => es.filter (fun | .set k _ _ => k.text != "invariants" | _ => true) ++ [.set ⟨"invariants", default⟩ e default]
    | none => es
  let (program, init, asms, more) ← ofLoad "functions" (front plan extra es env defs)
  pure { plan, env, program, init, asms, more }

/-- The type with `f` of the bounds of each range. -/
partial def rebound (f : Int → Int → Ty) : Ty → Ty
  | .range a b => f a b
  | .opt t => .opt (rebound f t)
  | .set t => .set (rebound f t)
  | .seq t => .seq (rebound f t)
  | .map k v => .map (rebound f k) (rebound f v)
  | .res t e => .res (rebound f t) (rebound f e)
  | .tuple ts => .tuple (ts.map (rebound f))
  | t => t

def reboundAll (f : Int → Int → Ty) (ds : Defs) : Defs := ds.map (·.map (·.map (rebound f)))

/-- Whether `z` is computed from the marker and is not the marker itself. No constant of a source is that large and near it. -/
private def near (z : Int) : Bool := z != marker && decide (z.natAbs * 4 > marker.natAbs)

/-- The state type with the number left open. -/
partial def fitsOf (defs : Defs) (left : Nat) (t : Ty) : Except String Fits := do
  if left == 0 then throw "a type that contains itself has a bound that varies"
  let bound := fun (z : Int) => if z == marker then pure Bound.num else
    if near z then throw "a type has a bound that is computed from the number" else pure (Bound.const z)
  match t with
  | .never => pure .free
  | .range a b =>
    if b == marker - 1 then pure (.range (← bound a) .num false)
    else pure (.range (← bound a) (← bound b) true)
  | t => match elemOf t, armsOf defs t with
    | some t, _ => .list <$> fitsOf defs (left - 1) t
    | none, [] => throw "a type of another form has a bound that varies"
    | none, arms => .con <$> arms.mapM fun (i, ts) => do pure (i, ← ts.mapM (fitsOf defs (left - 1)))

partial def Fits.deep : Fits → Nat
  | .con arms => 1 + (arms.flatMap (·.2.map Fits.deep)).foldl max 0
  | .list t => 1 + t.deep
  | _ => 1

def Parts.lifted (p : Parts) (x : String) : Except String Lifted := do
  let ar := arityOf p.env
  let whole := { base := p.program, ar, init := p.init, asms := p.asms : Lifted }
  match raiseProg p.env false x ar p.program.prog with
  | .error (.name y) =>
    if y != x then ofM "lifting" (.error (.name y)) else
    -- A type has the constant as a bound.
    let prog ← ofM "lifting" (raiseProg p.env true x ar p.program.prog)
    let ds := p.program.prog.defs
    let fits ← fitsOf ds 32 p.program.state
    let at_ := fun (n z : Int) => if z == marker then n else z
    let upper := fun (n b : Int) => if b == marker - 1 then n - 1 else at_ n b
    let open_ := fun (a b : Int) => if a == marker || b == marker || b == marker - 1 then Ty.int else .range a b
    pure { whole with
      base := { p.program with prog := { prog with defs := reboundAll open_ ds } }
      types := some { defs := fun n => reboundAll (fun a b => .range (at_ n a) (upper n b)) ds, depth := fits.deep, fits } }
  | r => do pure { whole with base := { p.program with prog := ← ofM "lifting" r } }

/-- The program for one number. The last case does not occur, and `p.lifts` says so. -/
def Lifted.program (l : Lifted) (n : Int) : Program := (l.at n).getD l.base

/-- The list that the author calls inductive, if there is one. -/
def inductiveOf (g : Graph) (m : String) : Except String (Option Expr) := do
  let (_, _, _, es) ← canonical g m
  pure <| es.findSome? fun
    | .set k e _ => if k.text == "inductive" then some e else none
    | _ => none

/-! ## The command -/

open Lean Meta Elab Command

private def orThrow {α} : Except String α → MetaM α
  | .ok a => pure a
  | .error e => throwError e

private def head (e : Lean.Expr) : MetaM Lean.Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e) with
  | .ok r => pure r
  | .error _ => throwError "the kernel cannot evaluate{indentExpr e}"

/-- The value that `e` returns, by evaluation with the number as a variable. -/
private def value (what : String) (e : Lean.Expr) : MetaM Lean.Expr := do
  let r ← head e
  match r.getAppFn.constName? with
  | some ``Except.ok | some ``Load.ok | some ``SourceSem.Res.ok => pure r.appArg!
  | _ => throwError "{what}: the reader has no value for every number"

private def both (e : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr) := do
  let r ← head e
  unless r.isAppOfArity ``Prod.mk 4 do throwError "not a pair"
  pure (r.appFn!.appArg!, r.appArg!)

/-- `h : P`, for an equation `P` that the kernel must find true by evaluation. -/
private def evaluated (p : Lean.Expr) : MetaM Lean.Expr := do
  let some (a, _, r) := p.eq? | throwError "not an equation"
  pure (mkApp2 (mkConst ``id [0]) p (mkApp2 (mkConst ``Eq.refl [← getLevel a]) a r))

theorem readLast (P : Int → Prop) (hi : Int) (h : P hi) : ∀ n, hi ≤ n → n ≤ hi → P n := by
  intro n low high
  exact (Int.le_antisymm low high) ▸ h

theorem readNext (P : Int → Prop) (lo hi : Int) (h : P lo)
    (tail : ∀ n, lo + 1 ≤ n → n ≤ hi → P n) : ∀ n, lo ≤ n → n ≤ hi → P n := by
  intro n low high
  by_cases same : lo = n
  · exact same ▸ h
  · exact tail n (by omega) high

/-- The linker inspects the shape of folded ranges to collect calls. When it
cannot reduce with a variable endpoint, check the very same front equation
at every requested literal of a short interval. -/
private def readFront (lo hi : Int) (n low high t : Lean.Expr) : MetaM Lean.Expr := do
  if hi < lo || (hi - lo + 1).toNat > Sym.spanMost then return ← evaluated t
  let some (_, lhs, rhs) := t.eq? | throwError "expected the reader equation"
  if let .ok true := Kernel.isDefEq (← getEnv) (← getLCtx) lhs rhs then return ← evaluated t
  let pred ← mkLambdaFVars #[n] t
  let at_ := fun z => evaluated (t.replaceFVars #[n] #[toExpr (z : Int)])
  let mut proof := mkApp3 (mkConst ``readLast) pred (toExpr hi) (← at_ hi)
  for z in (Sym.intsFrom lo (hi - lo).toNat).reverse do
    proof := mkApp5 (mkConst ``readNext) pred (toExpr z) (toExpr hi) (← at_ z) proof
  return mkApp3 proof n low high

private def fill (thm : Name) (known : List (Name × Lean.Expr)) (frontProof : Lean.Expr → MetaM Lean.Expr) : MetaM Lean.Expr := do
  let mut proof := mkConst thm
  let mut type := (← getConstInfo thm).type
  while type.isForall do
    let .forallE x t b _ := type | unreachable!
    let arg ← match known.lookup x with
      | some e => pure e
      | none => if x == `h8 then frontProof t else evaluated t
    proof := mkApp proof arg
    type := b.instantiate1 arg
  pure proof

def scopeOfList : List Setting → Lean.Expr
  | [] => mkConst ``Scope.Full
  | x :: xs => mkApp2 (mkConst ``Scope.Projected) (toExpr x) (toExpr xs)

private def declare (what : String) (name : Name) (type value : Lean.Expr) (thm : Bool) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if type.hasFVar || value.hasFVar || type.hasMVar || value.hasMVar then throwError "{name}: open term"
  try addDecl <| if thm then .thmDecl { name, levelParams := [], type, value }
    else .defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  catch _ => throwError "{name}: {what}"

def quoteBound : Bound → Lean.Expr
  | .num => mkConst ``Bound.num
  | .const z => mkApp (mkConst ``Bound.const) (toExpr z)

partial def quoteFits : Fits → Lean.Expr
  | .free => mkConst ``Fits.free
  | .range a b inc => mkApp3 (mkConst ``Fits.range) (quoteBound a) (quoteBound b) (toExpr inc)
  | .list t => mkApp (mkConst ``Fits.list) (quoteFits t)
  | .con arms =>
    let list := fun (α : Lean.Expr) (es : List Lean.Expr) => es.foldr (mkApp3 (mkConst ``List.cons [0]) α) (mkApp (mkConst ``List.nil [0]) α)
    let (nat, fits) := (mkConst ``Nat, mkApp (mkConst ``List [0]) (mkConst ``Fits))
    mkApp (mkConst ``Fits.con) (list (mkApp2 (mkConst ``Prod [0, 0]) nat fits) (arms.map fun (i, fs) =>
      mkApp4 (mkConst ``Prod.mk [0, 0]) nat fits (mkRawNatLit i) (list (mkConst ``Fits) (fs.map quoteFits))))

/-- `defs` is the definitions of the source as a function of the number, for a program in which they depend on it. -/
def quoteLifted (l : Lifted) (defs : Lean.Expr) : Lean.Expr :=
  let typing := mkConst ``Typing
  let types := match l.types with
    | none => mkApp (mkConst ``Option.none [0]) typing
    | some t => mkApp2 (mkConst ``Option.some [0]) typing (mkApp3 (mkConst ``Typing.mk) defs (mkRawNatLit t.depth) (quoteFits t.fits))
  mkApp5 (mkConst ``Lifted.mk) (toExpr l.base) (mkApp2 (mkConst ``Arity.mk) (toExpr l.ar.funcs) (toExpr l.ar.acts))
    (mkRawNatLit l.init) (toExpr l.asms) types

def readGraph (path : String) : IO Graph := do
  match Json.parse (← IO.FS.readFile path) >>= decodeGraph with
  | .ok g => pure g
  | .error e => throw (.userError s!"{path}: {e}")

/-- See the head of this file. -/
elab "number_read " p:ident path:str model:str const:str lower:num upper:num : command => liftTermElabM do
  let (lo, hi) := (Int.ofNat lower.getNat, Int.ofNat upper.getNat)
  let (m, x) := (model.getString, const.getString)
  let g ← readGraph path.getString
  let some o := ownerOf g m x | throwError "model {m} gives {x} no value, or its name is in two files"
  let [v] := values g o x | throwError "model {o} gives {x} more than one value"
  let ns := p.getId
  let new ← orThrow (partsOf (withNumber g o x marker) m)
  let (int, str) := (mkConst ``Int, fun (s : String) => toExpr s)
  let c := fun (x : Name) => mkConst (ns ++ x)
  let (graph, owner, lifted, program) := (c `graph, c `owner, c `lifted, c `program)
  let (init, asms) := (mkRawNatLit new.init, toExpr new.asms)
  declare "graph" (ns ++ `graph) (mkConst ``Graph) (toExpr g) false
  declare "owner" (ns ++ `owner) (mkConst ``String) (str o) false
  let raised ← orThrow (new.lifted x)
  if raised.types.isSome then throwError "a type has {x} as a bound"
  declare "lifted" (ns ++ `lifted) (mkConst ``Lifted) (quoteLifted raised (mkConst ``Unit)) false
  declare "program" (ns ++ `program) (← mkArrow int (mkConst ``Program)) (mkApp (mkConst ``Lifted.program) lifted) false
  let (mE, xE, vE) := (str m, str x, toExpr v)
  let owned ← mkEq (← mkAppM ``ownerOf #[graph, mE, xE]) (← mkAppM ``Option.some #[owner])
  declare "the owner of the constant" (ns ++ `owned) owned (← evaluated owned) true
  declare "value" (ns ++ `own) (mkConst ``Surface.Expr) vE false
  let once ← mkEq (← mkAppM ``values #[graph, owner, xE]) (← mkListLit (mkConst ``Surface.Expr) [c `own])
  declare "the value of the constant" (ns ++ `once) once (← evaluated once) true
  -- One program for all numbers.
  let lifts := mkApp2 (mkConst ``LiftsTo) lifted program
  let proof ← withLocalDeclD `n int fun n => do
    mkLambdaFVars #[n] (← evaluated (← mkEq (← mkAppM ``Lifted.at #[lifted, n]) (← mkAppM ``Option.some #[mkApp program n])))
  declare "the program has another shape for other numbers" (ns ++ `lifts) lifts proof true
  -- The description of the source.
  let scope := scopeOfList (SourceDraft.omitted new.plan)
  let coverage := toExpr (coverageOf new.plan)
  declare "scope" (ns ++ `scope) (mkConst ``SourceDraft.Scope) scope false
  declare "coverage" (ns ++ `coverage) (mkConst ``F0.Canonical.Coverage) coverage false
  let pending ← mkAppM ``pendingOf #[graph, mE]
  let described := mkAppN (mkConst ``DescribedAs) #[graph, mE, owner, xE, c `scope, pending, c `coverage]
  let graphAt (n : Lean.Expr) := mkAppM ``withNumber #[graph, owner, xE, n]
  let proof ← withLocalDeclD `n int fun n => do
    let g' ← graphAt n
    let a ← evaluated (← mkEq (← mkAppM ``describes #[g', mE, c `scope, toExpr ([] : List Setting), c `coverage]) (mkConst ``Bool.true))
    let b ← evaluated (← mkEq (← mkAppM ``pendingOf #[g', mE]) pending)
    mkLambdaFVars #[n] (← mkAppM ``And.intro #[a, b])
  declare "the description of the source" (ns ++ `described) described proof true
  -- The reader.
  let readsAs := mkAppN (mkConst ``ReadsAs) #[graph, mE, owner, xE, toExpr lo, toExpr hi, program, init, asms]
  let some target ← unfoldDefinition? readsAs | throwError "ReadsAs"
  let proof ← forallTelescope target.headBeta fun xs _ => do
    let #[n, from_, to_, low, high, assumed, vs, start, some_] := xs | throwError "ReadsAs"
    let g' ← graphAt n
    let (plan, _) ← both (← value "admission" (← mkAppM ``prepare #[g', mE]))
    let shown ← mkAppM ``Frontend.SafetyProjection.graph #[← mkAppM ``Loading.Plan.view #[plan]]
    let (y, all) ← both (← value "items" (← mkAppM ``SourceSem.entryItems #[shown]))
    let items ← withLocalDeclD `i (mkConst ``Item) fun i => do
      mkAppM ``List.filter #[← mkLambdaFVars #[i] (← mkAppM ``not #[← mkAppM ``isTest #[i]]), all]
    let model ← value "model" (← mkAppM ``SourceSem.selectModel #[mE, items])
    let es ← mkAppM ``entriesOf #[model]
    let (gs, env) ← both (← value "constants" (← mkAppM ``environmentK #[xE, n, items, es]))
    let defs := toExpr new.program.prog.defs
    let known : List (Name × Lean.Expr) := [(`g, g'), (`m, mE), (`x, xE), (`n, n), (`v, vE), (`plan, plan), (`y, y),
      (`all, all), (`model, model), (`gs, gs), (`env, env), (`defs, defs), (`P, mkApp program n), (`init, init), (`asms, asms), (`vs, vs),
      (`low, low), (`high, high), (`assumed, assumed), (`start, start), (`some_, some_)]
    mkLambdaFVars xs (← fill ``read_number known (readFront lo hi n from_ to_))
  declare "the reader gives another program for other numbers" (ns ++ `reads) readsAs proof true

end F0.V11.Number
