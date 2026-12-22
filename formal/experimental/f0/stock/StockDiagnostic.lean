import StockInput

namespace Stock
open Surface SourceSem Ledger
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def field (name : String) : Expr → Bool
  | .mk (.field (.mk .selfValue _) f) _ => f.text == name
  | _ => false

private def integer (ctx : Ctx) (e : Expr) (env : Env := ⟨[],none,[]⟩) : Option Int := do
  let .ok (.int n) := eval budget ctx env e | none
  return n

private def delta (ctx : Ctx) (env : Env) (name : String) (e : Expr) : Option Int := do
  let .mk (.binary op src rhs) _ := e | none
  guard (field name src)
  let n ← integer ctx rhs env
  match op with
  | .add => return n
  | .sub => return -n
  | _ => none

-- The reader proposes deltas. Corresponds checks the actual step on every row.
private def action (ctx : Ctx) (call : Expr) : Option Ledger.Arm := do
  let .mk (.method (.mk .selfValue _) m []) _ := call | none
  let fn ← method? ctx .action m.text
  guard fn.params.isEmpty
  let .mk (.require .. :: rest) body _ := fn.body | none
  let empty : Env := ⟨[],none,[]⟩
  let env ← match rest with
    | [] => some empty
    | [.let_ pat none rhs _] => do
      let .ok v := eval budget ctx empty rhs | none
      pure (empty.bind (← patternName pat) v none)
    | _ => none
  let .mk (.struct _ [] [(f,some x),(h,some y)] none) site := body | none
  guard (f.text == "free" && h.text == "held")
  return ⟨← delta ctx env "free" x, ← delta ctx env "held" y, site⟩

private def sumTotal (ctx : Ctx) (fn : FnItem) : Option Int := do
  let .mk [] (.mk (.binary .eq (.mk (.binary .add a b) _) rhs) _) _ := fn.body | none
  guard (field "free" a && field "held" b)
  integer ctx rhs

open InductiveFrame

private def candidate (ctx : Ctx) (refs : List Reference) : Option Candidate := do
  let sum :: rest := refs | none
  let total ← sumTotal ctx sum.fn
  match rest with
  | [] => return ⟨total,none,none⟩
  | [ref] =>
    let fn := ref.fn
    let .mk [] (.mk (.binary .and (.mk (.binary .ge a x) _)
      (.mk (.binary .ge b y) _)) _) _ := fn.body | none
    guard (field "free" a && field "held" b)
    return ⟨total,some (← integer ctx x),some (← integer ctx y)⟩
  | _ => none

def program {g} (p : Input g) : Option Program := do
  let ctx := p.ctx
  let starts := p.starts
  let [.record "State" ["free","held"] (.cons (.int x) (.cons (.int y) .nil))] := starts | none
  let .mk [] (.mk (.any [] (.arms [r,c])) _) _ := ctx.frame.next.body | none
  let [(_,sum),(_,bound)] := ctx.frame.requests | none
  let .mk [] (.mk (.binary .le z rhs) _) _ := bound.body | none
  guard (field "held" z)
  return ⟨⟨x,y⟩, ← action ctx r, ← action ctx c, ← sumTotal ctx sum,
    ← integer ctx rhs, ← candidate ctx p.metadata.refs⟩

-- Compare the actual ordered predicate evaluations with the candidate on
-- arbitrary rows, retaining checked addition and short-circuit conjunction.
def evaluations {g} (p : Input g) (s : Counts) :=
  p.metadata.refs.map fun r => evalBlock budget p.ctx ⟨[],some (row s),[]⟩ r.fn.body

def expected (i : Candidate) (s : Counts) : List (Res Val) :=
  let sum : Res Val := do
    let v ← add s.free s.held
    pure (.bool (decide (v = Val.int i.total)))
  match i.freeLower, i.heldLower with
  | some x, some y => [sum, do
      if ← boolOf (.ok (.bool (decide (s.free ≥ x)))) then
        pure (.bool (← boolOf (.ok (.bool (decide (s.held ≥ y))))))
      else pure (.bool false)]
  | none,none => [sum]
  | _,_ => [.gap (.frame "incomplete lower bounds")]

def Evidence (g : Graph) (test : Program → Prop) :=
  ∃ p : Input g, ∃ q, input g = some p ∧ program p = some q ∧
    Corresponds p.ctx p.starts q ∧ (∀ s, evaluations p s = expected q.candidate s) ∧ test q

theorem check {g : Graph} {test : Program → Prop}
    (ok : (input g).isSome) (hit : (program ((input g).get ok)).isSome)
    (d : Corresponds ((input g).get ok).ctx ((input g).get ok).starts
      ((program ((input g).get ok)).get hit))
    (eq : ∀ s, evaluations ((input g).get ok) s =
      expected ((program ((input g).get ok)).get hit).candidate s)
    (h : test ((program ((input g).get ok)).get hit)) : Evidence g test :=
  ⟨_,_,(Option.some_get ok).symm,(Option.some_get hit).symm,d,eq,h⟩

#time theorem obligations : Evidence original Obligations := by
  apply check isolated (by decide +kernel) (by ledger_bridge) (fun _ => rfl)
  normalize_program
  constructor
  case toClosed => ledger_closure
  case sumDefined => ledger_arithmetic
  case conservation => ledger_arithmetic
  case capacity => ledger_arithmetic

-- Truth of both declarations is exactly the strengthening on valid rows.
theorem declared_truth :
    ∃ p : Input original, ∃ q, input original = some p ∧ program p = some q ∧
      ∀ s : Counts, s.valid → (q.candidate.holds s ↔
        evaluations p s = [.ok (.bool true), .ok (.bool true)]) := by
  obtain ⟨p,q,hp,hq,_,ev,o⟩ := obligations
  refine ⟨p,q,hp,hq,?_⟩
  have shape : ∃ x y, q.candidate.freeLower = some x ∧ q.candidate.heldLower = some y := by
    have ep := (Option.some_get isolated).trans hp
    cases Option.some.inj ep
    have hit : (program ((input original).get isolated)).isSome := by decide +kernel
    cases Option.some.inj ((Option.some_get hit).trans hq)
    exact ⟨_,_,rfl,rfl⟩
  obtain ⟨x,y,hx,hy⟩ := shape
  intro s valid
  rw [ev,expected,hx,hy]
  by_cases range : inRange (s.free + s.held) = true
  · by_cases f : s.free ≥ x <;>
      simp [Candidate.holds,valid,hx,hy,lower,add,checked,range,Bind.bind,Res.bind,
        pure,boolOf,f,ge_iff_le]
  · have no : ¬ q.candidate.holds s := by
      intro h
      apply range
      simpa [inRange,F0.defined] using o.sumDefined s h
    simp [no,add,checked,range,Bind.bind,Res.bind]

theorem view_safe : ViewSafe original "conserved" := by
  obtain ⟨p,q,_,_,d,_,o⟩ := obligations
  exact ⟨_,p.accepted,establish p.ready d o⟩

end Stock
