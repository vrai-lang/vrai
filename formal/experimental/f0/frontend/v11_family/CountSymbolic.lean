import CountInduct
import FamilySymbolic

/-!
# Steps and states for every number as one command

`count_symbolic p "graph.json" "model" "X" lo hi` comes after `count_read` with the same arguments, and takes nothing else. It declares:

- `p.safe`: `p.context N` starts and is safe, steps included, for all positive `N`. This has no upper bound;
- `p.every`: `CountClaim` for the source, for each number of the domain;
- `p.source`: `StepStatementV11.Claim` for the source as it is, if its own number is in the domain.

The clauses are the declared invariants. The search is the one of `FamilySymbolic`, and nothing in it looks at a name of the source. It takes
the text from today's reader at one number, and compares it to a second. Neither is trusted: the kernel compares the text to
`p.context N` with `N` as a variable, computes the goals itself, and checks a certificate for each, one theorem `p.goal.i` for each.
-/

namespace F0.V11.Count
open Surface hiding Path
open NumberStatementV11 CountStatementV11 StepStatementV11
open Family (Kd Script Goal Asked obligations paths fuel kd bodies unfills unfillAs declare evaluated graphAt ofM front partsOf
  inductiveOf)
open Lean Meta Elab Command

deriving instance ToExpr for StepProperty

theorem grown_nil {ys} : Grown [] ys := trivial
theorem grown_unused {b xs ys} (h : Grown xs ys) : Grown (.unused :: xs) (b :: ys) := ⟨.inl rfl, h⟩
theorem grown_same {a xs ys} (h : Grown xs ys) : Grown (a :: xs) (a :: ys) := ⟨.inr rfl, h⟩

theorem ends_one : ∀ N : Nat, (1 : Int) + N = Int.ofNat N + 1 := fun N => Int.add_comm 1 N
theorem ends_zero : ∀ N : Nat, (0 : Int) + N = (Int.ofNat N - 1) + 1 := fun N => by
  have : Int.ofNat N = (N : Int) := rfl
  omega

/-! ## The text -/

/-- The ranges with `k` values in a type. -/
partial def rangesOf (k : Nat) : Ty → List Int
  | .range a b => if b - a + 1 == Int.ofNat k then [a] else []
  | .opt t | .set t | .seq t => rangesOf k t
  | .res a b | .map a b => rangesOf k a ++ rangesOf k b
  | .tuple ts => ts.flatMap (rangesOf k)
  | _ => []

mutual
/-- The mark for the range `lo ..= top`. -/
partial def markTy (lo top : Int) : Ty → Ty
  | .range a b => if a == lo && b == top then everyNumber else .range a b
  | .opt t => .opt (markTy lo top t)
  | .res a b => .res (markTy lo top a) (markTy lo top b)
  | .tuple ts => .tuple (ts.map (markTy lo top))
  | .set t => .set (markTy lo top t)
  | .seq t => .seq (markTy lo top t)
  | .map k v => .map (markTy lo top k) (markTy lo top v)
  | t => t
end

/-- The kind of a declared type, where `lo ..= top` is the range that varies. -/
partial def kindOf (env : Env) (lo top : Int) (ty : Ty) : MetaM Kd := match ty with
  | .bool => pure .bool
  | .range a b => do
    unless a == lo && b == top do throwError "the state holds a number that is no element of the range that varies"
    pure .name
  | .data d => do
    let rows ← ofM "constructors" (signature env d)
    if rows.all (·.isEmpty) then return .enum rows.length
    let [row] := rows | throwError "the state holds a type with arguments, which has no kind here"
    return .struct (← row.mapM fun (_, t) => kindOf env lo top t)
  | .map k v => do
    let .range a b := k | throwError "the state holds a map from a type that does not vary"
    unless a == lo && b == top do throwError "the state holds a map from another range than the one that varies"
    return .map (← kindOf env lo top v)
  | _ => throwError "the state holds a type that has no kind here"

/-- What a model asks to be proved, steps included. The kernel has seen nothing of it yet. -/
structure Wanted where
  asked : Asked
  table : List Core
  defs : Defs
  state : Ty
  first : Int
  props : List StepProperty
  /-- The bodies of the step properties. -/
  steps : List Core
  /-- How many goals are not about step properties. -/
  states : Nat

private def sample (g : Graph) (o x m : String) (k : Nat) : MetaM StepContext :=
  match readS (withNumber g o x (.ofNat k)) m with
  | .ok s => pure s
  | .error _ => throwError "the reader refuses the model at {x}={k}"

/-- Read the goals of a model, or say why there are none. -/
def wantedOf (g : Graph) (o m x : String) : MetaM Wanted := do
  let no {α} (why : MessageData) : MetaM α := throwError "{m} is not proved for every {x}: {why}"
  if (← inductiveOf g m).isSome then no "a list called inductive is not covered here"
  let k := 97
  let s ← sample g o x m k
  let (P, Q) := (s.context.base, s.table)
  if P.terminal.isSome then no "the model has a terminal predicate, which is not covered"
  unless s.context.constraints.isEmpty do no "the model has constraints, which are not covered"
  let parts ← partsOf (withNumber g o x (.ofNat k)) m
  -- The elements.
  let first ← match (parts.rows.flatMap fun rows => rows.flatMap (·.flatMap (rangesOf k))).eraseDups with
    | [a] => pure a
    | [] => no m!"no type of the state is a range with {x} values"
    | _ => no m!"more than one range has {x} values"
  let top := first + .ofNat k - 1
  let _elements : Family.Elems := numElems first
  let (fs, ts, qs) := (unfills k P.prog.funcs, unfillAs k P.prog.acts, unfills k Q.prog.funcs)
  let (defs, state) := (P.prog.defs.map (·.map (·.map (markTy first top))), markTy first top P.state)
  -- Is it the text at another number too?
  let s' ← sample g o x m (k + 1)
  let same {α} [ToExpr α] (a b : α) : Bool := toExpr a == toExpr b
  let last := top + 1
  unless same s'.context.base.prog.funcs (Family.fills (k + 1) fs) && same s'.context.base.prog.acts (Family.fillAs (k + 1) ts) &&
      same s'.table.prog.funcs (Family.fills (k + 1) qs) do no m!"the program depends on {x} beside its {x} elements"
  unless same s'.context.base.prog.defs (fillDefs (.range first last) defs) && same s'.context.base.state (fillTy (.range first last) state) do
    no m!"the types depend on {x} beside the range with {x} values"
  -- The kind of a state.
  let (typed, _, _) ← match front (link parts.env) (fun d => (.data d, false)) parts.plan [] (entriesOf parts.model) parts.env parts.defs with
    | .ok r => pure r
    | _ => no "state type"
  let S ← kindOf parts.env first top typed.state
  unless fits defs 64 state S do no "a state may leave the bounds of its type"
  let name (i : Nat) := ((nth parts.env.funcs i).map (·.item.name.text)).getD s!"function {i}"
  let some clauses := bodies fs P.invariants | no "invariants"
  let some initial := nth ts parts.init | no "init"
  let some step := nth ts P.next | no "next"
  let t : Script := { fs, ts, S, clauses, init := initial, next := step, stuck := P.deadlock }
  for (e, i) in clauses.zip P.invariants do
    let some .bool := kd fs fuel [S] e | no m!"{name i} says something that no formula here can say"
  unless t.fine do no "an expression of the model has no kind here"
  let some states := obligations t | no "a guard or a clause says something that no formula here can say"
  -- The step properties.
  let some steps := bodies qs (s.properties.map (·.pred)) | no "step properties"
  for (e, p) in steps.zip s.properties do
    unless stepsFine t qs [e] do no m!"{p.name} may have a fault on two states of the kind"
  let some more := stepGoals t qs steps | no "a step property says something that no formula here can say"
  let abouts := ((paths t.fs t.ts t.S fuel 0 [.state] t.next).getD []).flatMap fun _ =>
    s.properties.map fun p => s!"{p.name} does not hold of a step"
  pure { table := qs, defs, state, first, props := s.properties, steps, states := states.length
         asked := { script := t, next := P.next, invariants := P.invariants, more := [], goals := states ++ more
                    about := Family.labels t (P.invariants.map name) ++ abouts, say := Family.say parts.env typed.state } }

/-! ## The command -/

/-- The theorem with these arguments, by name. An equation that is not among them, for one number or for each, is left to the kernel. -/
private def settle (thm : Name) (known : List (Name × Lean.Expr)) : MetaM Lean.Expr := do
  let mut proof := mkConst thm
  let mut type := (← getConstInfo thm).type
  -- A field may have the name of a parameter, which comes first.
  let mut rest := known
  while type.isForall do
    let .forallE x t b _ := type | unreachable!
    let arg ← match rest.lookup x with
      | some e => do
        rest := rest.filter (·.1 != x)
        pure e
      | none => forallTelescope t fun xs e => do mkLambdaFVars xs (← evaluated e)
    proof := mkApp proof arg
    type := (b.instantiate1 arg).headBeta
  pure proof

/-- See the head of this file. -/
elab "count_symbolic " p:ident path:str model:str const:str low:num high:num : command => liftTermElabM do
  let (m, x, ns) := (model.getString, const.getString, p.getId)
  let (lo, hi) := (Int.ofNat low.getNat, Int.ofNat high.getNat)
  unless 1 ≤ lo do throwError "{x} may be {lo}, and a proof here is about positive numbers"
  let g ← graphAt path.getString
  let some o := ownerOf g m x | throwError "model {m} gives {x} no value"
  let [.mk (.int own) _] := values g o x | throwError "model {o} gives {x} no number"
  let w ← wantedOf g o m x
  let (ends, top) ← match w.first with
    | 1 => pure (mkConst ``ends_one, mkConst ``Int.ofNat)
    | 0 => do
      let top ← withLocalDeclD `N (mkConst ``Nat) fun N => do
        mkLambdaFVars #[N] (← mkAppM ``HSub.hSub #[mkApp (mkConst ``Int.ofNat) N, toExpr (1 : Int)])
      pure (mkConst ``ends_zero, top)
    | a => throwError "a range that starts at {a} is not covered"
  let certs ← w.asked.prove m x
  let { script := t, next, invariants, goals, .. } := w.asked
  let c (y : Name) := mkConst (ns ++ y)
  let value ← mkAppM ``Script.mk #[toExpr t.fs, toExpr t.ts, toExpr t.S, toExpr t.clauses, toExpr t.init, toExpr t.next, toExpr t.stuck]
  declare (ns ++ `text) (mkConst ``Script) value false
  declare (ns ++ `table) (mkApp (mkConst ``List [0]) (mkConst ``Core)) (toExpr w.table) false
  let (tE, qsE, SE) := (c `text, c `table, mkApp (mkConst ``Script.S) (c `text))
  let yes := mkConst ``Bool.true
  -- One theorem for each goal. Lean's heartbeat limit counts for each.
  let mut proofs := []
  for ((g, cert), i) in (goals.zip certs).zipIdx do
    let goal := ns ++ `goal |>.num i
    let type ← mkEq (← mkAppM ``Goal.closes #[SE, toExpr g, toExpr cert]) yes
    withCurrHeartbeats do declare goal type (← evaluated type) true
    proofs := proofs ++ [(cert, mkConst goal)]
  let closes (gs : List (Family.Cert × Lean.Expr)) : MetaM Lean.Expr := do
    gs.foldrM (fun (cert, h) rest => mkAppM ``Family.closes_cons #[toExpr cert, h, rest]) (← mkAppOptM ``Family.closes_nil #[some SE])
  withCurrHeartbeats do
  let text := [(`t, tE), (`qs, qsE), (`ds, toExpr w.defs), (`state, toExpr w.state), (`props, toExpr w.props), (`next, mkRawNatLit next),
    (`invs, toExpr invariants), (`init, c `start), (`S, c `context), (`lo, toExpr w.first), (`top, top)]
  let settled ← settle ``settled_of (text ++ [(`gs, toExpr (goals.take w.states)), (`closes, ← closes (proofs.take w.states))])
  let mut grown ← mkAppOptM ``grown_nil #[some (toExpr (w.table.drop t.fs.length))]
  for (a, b) in (t.fs.zip w.table).reverse do
    grown ← match a with
      | .unused => mkAppOptM ``grown_unused #[some (toExpr b), none, none, some grown]
      | _ => mkAppOptM ``grown_same #[some (toExpr a), none, none, some grown]
  let stepping ← settle ``stepping_of (text ++ [(`es, toExpr w.steps), (`gs, toExpr (goals.drop w.states)), (`grown, grown),
    (`closes, ← closes (proofs.drop w.states))])
  let written ← settle ``Written.mk (text ++ [(`ends, ends)])
  let safe ← mkAppM ``safe_steps #[written, settled, stepping]
  let goal ← withLocalDeclD `N (mkConst ``Nat) fun N => do
    mkForallFVars #[N] (← mkArrow (← mkAppM ``LT.lt #[mkNatLit 0, N])
      (mkApp3 (mkConst ``SafeFor) (c `context) (c `start) (mkApp (mkConst ``Int.ofNat) N)))
  declare (ns ++ `safe) goal safe true
  let size := (certs.map Family.Cert.size).foldl (· + ·) 0
  logInfo m!"symbolic-preservation (clauses={t.clauses.length}, inductive=0, goals={goals.length}, moves={size})"
  -- The claims.
  let z (k : Int) : Lean.Expr := toExpr k
  let le (a b : Int) : MetaM Lean.Expr := do mkDecideProof (← mkAppM ``LE.le #[z a, z b])
  let domain := mkAppN (mkConst ``safe_domain) #[c `context, c `start, z lo, z hi, ← le 1 lo, c `safe]
  let claimed := mkApp (c `claimed) domain
  let .forallE _ _ claim _ ← inferType (c `claimed) | throwError "claimed"
  declare (ns ++ `every) claim claimed true
  if lo ≤ own && own ≤ hi then
    let source ← mkAppM ``CountStatementV11.at_source #[c `every, c `once, ← le lo own, ← le own hi]
    declare (ns ++ `source) (← inferType source) source true

end F0.V11.Count
