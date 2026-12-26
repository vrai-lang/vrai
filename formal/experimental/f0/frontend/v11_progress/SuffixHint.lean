import RecoveryHint

/-! Untrusted search. The proof reads the families again and checks every action. -/
namespace F0.V11.Sym.Make
open Lean
open F0.V11.Progress (coreAt served answered)
open F0.V11.Progress.Filter (First)
open F0.V11.Progress.Suffix (cross apart canMove)

private partial def available (f : Fairness) (i : Nat) (x : Ctx) (s : Sv) : Make (Case First) := do
  let wants ← IO.mkRef []
  for k in f.clauses do
    let other := fun w => (x.cube.same sameDepth s w).bind fun b => .ok !b
    if let some ps ← path f.table x.cube wants (← IO.mkRef 100000) other [] budget [s] (.call k.act [.var 0]) then
      return .leaf (.path ps)
  oneOf "a fair stutter may miss the goal" x
    [⟨.steps, [s], coreAt 0 (.atom i), true, .now⟩] (← wants.get) (available f i · s)

private partial def different (x : Ctx) (p : Sv) : Make (Case Unit) := do
  let some (_, [a, b]) := p.fields x.cube | stop "the action results are not a pair" x
  let same := x.cube.same sameDepth a b
  if let .ok false := same then return .leaf ()
  onward "two restrictions may allow the same change" x (needs same) (different · p)

private def suffix (args : List String) (proposal : Option String := none) : IO UInt32 := do
  let graph :: model :: out :: rest := args | throw (.userError "usage: graph model out [option=number ...]")
  let opts ← ofE "option" (rest.foldlM Options.read {})
  let g ← graphFile graph
  let c ← stubOf g model
  let some (f, r, j) := Progress.Suffix.read g model | throw (.userError "no supported restricted recurrence")
  let .always (.eventually (.atom i)) := j.form | throw (.userError "expected recurrence")
  let a :: b :: _ := r.clauses | throw (.userError "need two restrictions")
  unless c.steps.isEmpty do throw (.userError "step constraints")
  let some init := Loads.initOf g model | throw (.userError "no init")
  let (_, v) ← firstStart c init (opts.sets > 0)
  let (shape, sk) ← ofE "skeleton" do
    let (env, t) ← stateType g model
    (skeleton env opts.cap opts.span opts.seq opts.ints t v "s").run {}
  let base ← match proposal with
    | none => pure c
    | some file => do stubOf (← graphFile file) model
  let (hint, _, _) := hintOf c.base base.base shape sk opts.marks
  let h := Progress.Filter.bare hint
  let makeJob : Context → Prog → IO Job := fun ctx s => do
    return {
      c := ctx, h := { h with steps := s }, names := sk.names, labels := #[],
      frames := ← IO.mkRef #[], known := ← IO.mkRef #[], limit := opts.limit, guards := opts.guards,
      fresh := opts.fresh, log := false, piece := opts.piece, judged := none, pin := opts.pin,
      phase := "edges", failed := ← IO.mkRef none, sets := opts.sets > 0, own := opts.own,
      divided := ← IO.mkRef none }
  let raw := Progress.Filter.raw c
  let fairJob ← makeJob { raw with base := { raw.base with prog := f.table } } c.base.prog
  let premise ← makeJob { raw with base := { raw.base with prog := r.table } } r.table
  let here ← makeJob c j.table
  let pair := fun {α : Type} (goal : Goal α) (k : Clause) =>
    acting goal (source raw h) [] (budget + 1) [h.shape] (paired k.act)
  let one := fun {α : Type} (goal : Goal α) =>
    acting goal (source c h) [] budget [h.shape] (.ret (.var 0))
  let unit := fun (_ : Unit) => 3
  let cost := fun (ts : List Total) => 3 + weights ts
  let permit := fun (ts : Option (List Total)) => cost (ts.getD [])
  let via := f.clauses.all (!·.strong)
  let q := backlog h
  let mut parts := if via then [("detour", enc q)] else []
  for (k, n) in f.clauses.zipIdx do
    let member ← (pair (pairs₁ serveWeight (serving₁ c) fun _ => served c) k).run
      { fairJob with h := { h with steps := f.table } }
    let under := Progress.Suffix.constrained c h
    let admit := fun {α : Type} [Enc α] (weight : α → Nat) (goal : Goal α) => do
      let allowed ← (acting goal (source raw under) [] (budget + 1) [h.shape] (paired k.act)).run
        { fairJob with h := { under with steps := c.base.prog } }
      return written weight opts.piece s!"allowed{n}" allowed
    let checks ← if via then
        admit permitWeight (pairs₁ permitWeight (recover c q) (Progress.Recovery.possible c q))
      else admit permit (pairs₁ permit (permitted c) (Progress.Filter.admitted c))
    parts := parts ++ written serveWeight opts.piece s!"member{n}" member ++ checks
  for (k, n) in r.clauses.zipIdx do
    let clean ← (pair (pairs₁ unit (fun _ _ => pure (.leaf ())) fun _ _ _ _ _ => true) k).run premise
    parts := parts ++ written unit opts.piece s!"defined{n}" clean
  let differentPair := pairs₁ unit different fun _ => apart
  let disjoint ← (acting differentPair (source raw h) [] (budget + 2) [h.shape] (cross a b)).run premise
  let answer ← (one (ones₁ cost (answering₁ j.form.atoms) fun T => answered T j.form.atoms)).run here
  let keep := Progress.Suffix.retained hint
  let goal := ones₁ firstCost (available f i) fun T => canMove T f i
  let result ← ((acting goal (source c keep) [] budget [h.shape] (.ret (.var 0))).run
    { here with h := { keep with steps := j.table } }).toBaseIO
  let .ok ready := result | do
    if let .error e := result then
      if (← here.failed.get).isNone then throw e
      IO.eprintln e
    return 2 -- Only the goal-or-enabled check calls for stronger state predicates.
  parts := parts ++ written unit opts.piece "disjoint" disjoint ++ written cost opts.piece "answer" answer ++
    written firstCost opts.piece "ready" ready
  let counts := [("fair", enc f.clauses.length), ("restricted", enc r.clauses.length), ("goal", enc i)]
  IO.FS.writeFile out ((Json.mkObj (counts ++ parts)).compress ++ "\n")
  return 0

/-- Select inside the existing search budget. Never drop a premise or
retry a failed certificate with different constraints. -/
def suffixMain (args : List String) : IO UInt32 := do
  if let "invariant" :: file :: rest := args then
    return ← suffix rest (some file)
  if let "response" :: graph :: model :: rest := args then
    if (Progress.Suffix.read (← graphFile graph) model).isSome then
      return ← suffix (graph :: model :: rest)
  fairMain args

end F0.V11.Sym.Make
