import SemEvalMatch

/- Source semantics by checked elaboration to the frozen source language.
   Only method tails and quantified predicate tails are extended. -/
namespace SemSystemV2
open Surface SourceSem SemEvalMatch

private def site : Block → Bool
  | .mk [] (.mk (.match_ ..) _) _ => true
  | .mk [] (.mk (.quant _ _ (.mk [] (.mk (.match_ ..) _) _)) _) _ => true
  | _ => false

def unchanged (g : Graph) : Bool :=
  !g.files.any fun f => f.ast.items.any fun
    | .impl i => i.items.any (site ·.body)
    | _ => false

def dispatch (ctx : Ctx) (bound : List String) (x : Expr) (arms : List Arm) : Option Expr :=
  (plan ctx bound x arms).map (render x)

theorem action_correspondence {ctx bound x arms tree}
    (h : plan ctx bound x arms = some tree) (env n s) :
    dispatch ctx bound x arms = some (render x tree) ∧
    runExpr ctx env bound n (.mk (.match_ x arms) s) = run n ctx env (render x tree) :=
  ⟨by simp [dispatch, h], by simp [runExpr, h, run_render]⟩

theorem expression_correspondence {ctx bound x arms tree}
    (h : plan ctx bound x arms = some tree) (env n s) :
    dispatch ctx bound x arms = some (render x tree) ∧
    evalExpr ctx env bound n (.mk (.match_ x arms) s) = eval n ctx env (render x tree) :=
  ⟨by simp [dispatch, h], by simp [evalExpr, h, eval_render]⟩

private def method (ctx : Ctx) (f : FnItem) : Option FnItem := do
  unless site f.body do return f
  let bound := f.params.map fun | .mk n .. => n.text
  let .mk [] e s := f.body | none
  let rewritten ← match e with
    | .mk (.match_ x arms) _ => dispatch ctx bound x arms
    | .mk (.quant q bs (.mk [] (.mk (.match_ x arms) _) t)) u => do
      let names ← bs.mapM fun | .mk p _ _ => patternName p
      let inner ← dispatch ctx (names ++ bound) x arms
      pure (Expr.mk (.quant q bs (.mk [] inner t)) u)
    | _ => none
  return {f with body := .mk [] rewritten s}

private def item (ctx : Ctx) : Item → Option Item
  | .impl i => do
    if i.ty.text == ctx.frame.state.name.text && i.traitPath.isNone then
      return .impl {i with items := ← i.items.mapM (method ctx)}
    return .impl i
  | it => some it

/-- No fallback on a rejected match. Never reuse lowering metadata after rewriting. -/
def lower (g : Graph) (m : String) : Option Graph := do
  if unchanged g then return g
  let .ok fr := readFrame g m | none
  let files ← g.files.mapM fun f => do
    let items ← f.ast.items.mapM (item ⟨fr, []⟩)
    return {f with ast := ⟨items⟩}
  return {g with files, lowered := []}

def Safe (g : Graph) (m : String) : Prop :=
  ∃ d, lower g m = some d ∧ SourceSem.Safe d m

def Violation (g : Graph) (m : String) (tr : List Val) (f : Failure) : Prop :=
  ∃ d, lower g m = some d ∧ SourceSem.Violation d m tr f

/-- Shared bridge. The consumer must identify its exact dispatch graph. -/
theorem safe_iff {g m d} (h : lower g m = some d) :
    SemSystemV2.Safe g m ↔ SourceSem.Safe d m := by
  simp [SemSystemV2.Safe, h]

theorem violation_iff {g m d} (h : lower g m = some d) (tr f) :
    SemSystemV2.Violation g m tr f ↔ SourceSem.Violation d m tr f := by
  simp [SemSystemV2.Violation, h]

theorem compatible {g : Graph} (h : unchanged g) (m : String) :
    lower g m = some g ∧
    (SemSystemV2.Safe g m ↔ SourceSem.Safe g m) ∧
    ∀ tr f, SemSystemV2.Violation g m tr f ↔ SourceSem.Violation g m tr f := by
  have eq : lower g m = some g := by simp [lower, h]
  exact ⟨eq, safe_iff eq, violation_iff eq⟩

end SemSystemV2
