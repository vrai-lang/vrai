import FilterTasks
import ProgressHint

/-! The untrusted writer for FilterCheck. Never imported by a proof. -/
namespace F0.V11.Sym.Make
open Lean
open F0.V11.Progress (on coreAt served answered)
open F0.V11.Progress.Filter (First Change)

instance : Enc First := ⟨fun
  | .outside t => at_ 0 [enc t]
  | .now t => at_ 1 [enc t]
  | .path ps => at_ 2 [enc ps]⟩
instance : Enc Change := ⟨fun
  | .same => at_ 0 []
  | .outside t => at_ 1 [enc t]
  | .already t => at_ 2 [enc t]
  | .after t => at_ 3 [enc t]⟩

def firstCost : First → Nat
  | .outside t | .now t => 3 + Total.weight t
  | .path ps => 3 + ps.length
def changeCost : Change → Nat
  | .same => 3
  | .outside t | .already t | .after t => 3 + Total.weight t

partial def readyAt (f : Fairness) (l : Clause) (r : Progress.Filter.Request) (x : Ctx) (s : Sv) : Make (Case First) := do
  let wants ← IO.mkRef []
  if r.reply then
    let other := fun w => (x.cube.same sameDepth s w).bind fun b => .ok !b
    if let some ps ← path f.table x.cube wants (← IO.mkRef 100000) other [] budget [s] (.call l.act [.var 0]) then
      return .leaf (.path ps)
  let outside := r.trigger.toList.map fun p => (⟨.steps, [s], coreAt 0 p, false, .outside⟩ : Way First)
  oneOf "the trigger may have no reply or changing action" x
    (outside ++ [⟨.steps, [s], coreAt 0 r.goal, true, .now⟩]) (← wants.get) (readyAt f l r · s)

partial def changed (r : Progress.Filter.Request) (x : Ctx) (p : Sv) : Make (Case Change) := do
  let some (_, [a, s]) := p.fields x.cube | stop "a step is no pair" x
  let same := x.cube.same sameDepth a s
  if let .ok true := same then return .leaf .same
  let outside := r.trigger.toList.map fun p => (⟨.steps, [a], coreAt 0 p, false, .outside⟩ : Way Change)
  let before : List (Way Change) := if r.reply then [⟨.steps, [a], coreAt 0 r.goal, true, .already⟩] else []
  oneOf "a change may lose the trigger or fail to reply" x
    (outside ++ before ++ [⟨.steps, [s], coreAt 0 r.target, true, .after⟩]) (needs same) (changed r · p)

partial def permitted (c : Context) (x : Ctx) (p : Sv) : Make (Case (Option (List Total))) := do
  let some (_, [a, s]) := p.fields x.cube | stop "a step is no pair" x
  let same := x.cube.same sameDepth a s
  if let .ok true := same then return .leaf none
  let mut ts := []
  for k in c.filters do
    let some t ← total .steps (some true) x budget [s] (on k.pred 0)
      | return ← onward "the fair action may leave the constraint" x (needs same) (permitted c · p)
    ts := t :: ts
  return .leaf (some ts.reverse)

private def filterMain (args : List String) : IO UInt32 := do
  let graph :: model :: out :: rest := args | throw (.userError "usage: graph model out [option=number ...]")
  let opts ← ofE "option" (rest.foldlM Options.read {})
  let g ← graphFile graph
  let c ← stubOf g model
  let some (f, js) := Progress.Filter.read g model | throw (.userError "no supported constrained request")
  let [l] := f.clauses | throw (.userError "need one fair action")
  unless c.steps.isEmpty do throw (.userError "step constraints")
  let some i := Loads.initOf g model | throw (.userError "no init")
  let (_, v) ← firstStart c i (opts.sets > 0)
  let (shape, sk) ← ofE "skeleton" do
    let (env, t) ← stateType g model
    (skeleton env opts.cap opts.span opts.seq opts.ints t v "s").run {}
  let (hint, _, _) := hintOf c.base c.base shape sk opts.marks
  let h := Progress.Filter.bare hint
  let makeJob : Context → Prog → IO Job := fun ctx s => do
    return {
      c := ctx, h := { h with steps := s }, names := sk.names, labels := #[],
      frames := ← IO.mkRef #[], known := ← IO.mkRef #[], limit := opts.limit, guards := opts.guards,
      fresh := opts.fresh, log := false, piece := opts.piece, judged := none, pin := opts.pin,
      phase := "edges", failed := ← IO.mkRef none, sets := opts.sets > 0, own := opts.own,
      divided := ← IO.mkRef none }
  let raw := Progress.Filter.raw c
  let helper ← makeJob { raw with base := { raw.base with prog := f.table } } c.base.prog
  let pair := fun {α : Type} (ctx : Context) (g : Goal α) (act : Nat) =>
    acting g (source ctx h) [] (budget + 1) [h.shape] (paired act)
  let one := fun {α : Type} (g : Goal α) =>
    acting g (source c h) [] budget [h.shape] (.ret (.var 0))
  let permitCost := fun (ts : Option (List Total)) => 3 + weights (ts.getD [])
  let member ← (pair raw (pairs₁ serveWeight (serving₁ c) fun _ => served c) l.act).run { helper with h := { h with steps := f.table } }
  let allowed ← (pair raw (pairs₁ permitCost (permitted c) (Progress.Filter.admitted c)) l.act).run helper
  let mut parts := written serveWeight opts.piece "member" member ++ written permitCost opts.piece "allowed" allowed
  for (j, n) in js.zipIdx do
    let some r := Progress.Filter.request j.form | throw (.userError "no rule for this property")
    let here ← makeJob c j.table
    let cost := fun ts => 3 + weights ts
    let a ← (one (ones₁ cost (answering₁ j.form.atoms) fun T => answered T j.form.atoms)).run here
    let b ← (one (ones₁ firstCost (readyAt f l r) fun T => Progress.Filter.first T f l r)).run here
    let d ← (pair c (pairs₁ changeCost (changed r) fun T => Progress.Filter.change T r) c.base.next).run here
    parts := parts ++ written cost opts.piece s!"answer{n}" a ++ written firstCost opts.piece s!"ready{n}" b ++
      written changeCost opts.piece s!"change{n}" d
  IO.FS.writeFile out ((Json.mkObj (("count", .num js.length) :: ("strong", .bool l.strong) :: parts)).compress ++ "\n")
  return 0

/-- Both writers share the request reader. The kernel rechecks the scope of the chosen claim. -/
def fairMain : List String → IO UInt32
  | "response" :: args => filterMain args
  | args => progressMain args

end F0.V11.Sym.Make
