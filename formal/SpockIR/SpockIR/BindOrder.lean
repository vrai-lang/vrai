import SpockIR.BigStep
import SpockIR.Equivariant

/-! #608. Ordered observations of a nested action, including the OPS-29 guard.
Exercise the evaluator on typed IR without involving a frontend or a certificate. -/
namespace SpockIR.BindOrder

private def lit (n : Int) : Expr := .mk (.int n) 0
private def slot (l : LocalId) : Expr := .mk (.local_ l) 2
private def field (l : LocalId) : Expr := .mk (.field (slot l) 0) 0
private def state (e : Expr) : Expr := .mk (.struct 0 [e]) 2
private def emit (e : Expr) : Step := .yield (state e)

private def good : Step := emit (lit 0)
private def bad : Step := emit (.mk (.binary .add (field 0) (lit 1)) 0)
private def callee : Step := .any [good, bad]
private def forward : Step := emit (.mk (.binary .add (field 1) (lit 0)) 0)
private def divide : Step := emit (.mk (.binary .div (lit 1) (field 1)) 0)
private def enabledWrap : Expr := .mk (.enabled 2 [slot 0]) 1

private def context (body k : Step) : Ctx :=
  let model : Model := ⟨"test", 0, 3, [], none, [], [], [], [], [], [], .null, .null,
    [], none, false, none, [], []⟩
  let self : Local := ⟨"self", 2⟩
  let actions : Array Action := #[
    ⟨"init", 0, [], emit (lit i64max)⟩,
    ⟨"callee", 1, [self], body⟩,
    ⟨"wrap", 1, [self, ⟨"t", 2⟩], .bind 1 1 [slot 0] k⟩,
    ⟨"next", 1, [self], .ite enabledWrap (.yield (slot 0)) .stop⟩]
  ⟨⟨#[.int, .bool, .defn 0], #[⟨"S", .struct [⟨"n", 0⟩]⟩], #[], #[], actions, 0, model⟩, #[]⟩

private def run (body k : Step) (a : ActionId := 2) : Outs :=
  outsF 32 (context body k) maxDepth a [.struct 0 [.int i64max]]

private def events (xs : Outs) : List String := xs.map fun
  | some (.ok () (.struct 0 [.int n])) => s!"yield {n}"
  | some (.err e _) => s!"{e.kind}: {e.msg}"
  | _ => "unexpected outcome"

private def exhaustive (xs : Outs) : String :=
  match collect xs with
  | .error e => s!"{e.kind}: {e.msg}"
  | .ok vs => s!"{vs.length} successors"

private def overflow := "undefined: integer overflow: 9223372036854775808"

-- Controls. The unbound callee itself retains the prefix. A stopped continuation
-- cannot hide the suffix, and a fault before the first success still wins.
#guard events (run callee forward 1) == ["yield 0", overflow]
#guard exhaustive (run callee forward) == overflow
#guard events (run callee .stop 3) == [overflow]
#guard events (run (.any [bad, good]) forward 3) == [overflow]
#guard events (run .stop forward 3) == []
#guard events (run (.any [good, emit (lit 2), good]) forward) == ["yield 0", "yield 2", "yield 0"]

-- The first continuation faults before the second callee branch.
#guard exhaustive (run callee divide) == "undefined: division by zero"

-- require enabled(self.wrap()) succeeds on the first continued yield.
#guard events (run callee forward 3) == ["yield 9223372036854775807"]

-- Same guard, environment and budget. First success accepts the yield, while
-- exhaustive enabledness refuses and ordinary collection identifies the fault.
#guard
  let c := context callee forward
  let args := [Val.struct 0 [.int i64max]]
  let env := Env.ofArgs args 1
  match evalF 32 c maxDepth env enabledWrap, evalS 32 c maxDepth env enabledWrap,
      collect (outsF 31 c maxDepth 2 args) with
  | .ok (.bool true), .error (.unsupported msg), .error (.undefined fault) =>
    msg == symErr.msg && fault == "integer overflow: 9223372036854775808"
  | _, _, _ => false

-- The exhaustive observer must still see the later fault. Check the actual guard
-- evaluation, before runActionS can turn any other failure into the same refusal.
private def symmetricGuard (body : Step) (k : Step := forward) : String :=
  let env := Env.ofArgs [.struct 0 [.int i64max]] 1
  match evalS 32 (context body k) maxDepth env enabledWrap with
  | .ok (.bool true) => "enabled"
  | .ok (.bool false) => "disabled"
  | .error e => s!"{e.kind}: {e.msg}"
  | _ => "unexpected"

#guard symmetricGuard good == "enabled"
#guard symmetricGuard callee == "unsupported: " ++ symErr.msg
#guard symmetricGuard good .stop == "disabled"
#guard symmetricGuard callee .stop == "unsupported: " ++ symErr.msg
#guard symmetricGuard (.any [bad, good]) == "unsupported: " ++ symErr.msg

-- A later callee fault remains observable *after* the continued prefix.
#guard events (run callee forward) == ["yield 0", overflow]

-- Expand a whole block per yield, preserving duplicates and errors on both sides.
#guard events (run (.any [good, emit (lit 2), bad]) (.any [forward, forward])) ==
  ["yield 0", "yield 0", "yield 2", "yield 2", overflow]
#guard events (run callee divide) == ["undefined: division by zero", overflow]

-- Compare the raw list, including multiplicity, the exact fault and its caller state.
theorem ordered_blocks :
    run (.any [good, emit (lit 2), bad]) (.any [forward, forward]) =
      [some (.ok () (.struct 0 [.int 0])), some (.ok () (.struct 0 [.int 0])),
       some (.ok () (.struct 0 [.int 2])), some (.ok () (.struct 0 [.int 2])),
       some (.err (.undefined "integer overflow: 9223372036854775808") default)] := by
  cbv

-- The first callee yield alone does not establish enabledness. A stopped block
-- can be followed by a successful continuation and then a fault.
private def nonzero : Step := .ite (.mk (.binary .ne (field 1) (lit 0)) 1) forward .stop
#guard events (run (.any [good, emit (lit 2), bad]) nonzero 3) == ["yield 9223372036854775807"]
#guard events (run callee nonzero 3) == [overflow]

-- A budget fault in the deeper branch cannot erase a later, shallower yield.
private def atBudget (n : Nat) : Outs :=
  outsF n (context (.any [bad, good]) (.yield (slot 1))) maxDepth 2 [.struct 0 [.int i64max]]

#guard events (atBudget 0) == ["limit: " ++ budgetErr.msg]
#guard events (atBudget 5) == ["limit: " ++ budgetErr.msg, "yield 0"]
#guard events (atBudget 7) == [overflow, "yield 0"]

-- Membership beyond a budget fault does not follow from OLe. Check the exact
-- starting stream and transport the second event to every larger budget.
theorem yield_after_budget (m : Nat) (hm : 5 ≤ m) :
    some (.ok () (.struct 0 [.int 0])) ∈ atBudget m := by
  have start : atBudget 5 =
      [some (.err budgetErr default), some (.ok () (.struct 0 [.int 0]))] := by cbv
  have growth : OExt (atBudget 5) (atBudget m) := outsF_ext hm _ _ _ _
  apply growth.success
  rw [start]
  exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

-- The bind itself spends no recursive function fuel. Both frames receive the same fuel.
private def atFuel (fuel : Nat) : Outs :=
  let f : Function := ⟨"id", 1, [⟨"x", 2⟩], 2, slot 0, true⟩
  let callId := fun e => Step.yield (.mk (.call 0 [e]) 2)
  let c := context (.any [callId (slot 0), good]) (callId (slot 1))
  outsF 32 { c with prog.fns := #[f] } fuel 2 [.struct 0 [.int 2]]

#guard events (atFuel 0) == List.replicate 2 s!"limit: a recursion deeper than {maxDepth} calls"
#guard events (atFuel 1) == ["yield 2", "yield 0"]

end SpockIR.BindOrder

#print axioms SpockIR.BindOrder.ordered_blocks
#print axioms SpockIR.BindOrder.yield_after_budget
#print axioms SpockIR.Prog.eval_forward
#print axioms SpockIR.eval_stepD_bind
#print axioms SpockIR.eval_stepD_bind_args_error
#print axioms SpockIR.none_not_mem_outsF
#print axioms SpockIR.collect_forward_ok
#print axioms SpockIR.run_stepD_iff
#print axioms SpockIR.runAction_ok
#print axioms SpockIR.runAction_error
#print axioms SpockIR.outsF_ext
#print axioms SpockIR.collect_outsF_mono
#print axioms SpockIR.firstOk_outsF_mono
#print axioms SpockIR.call_sem_yield
#print axioms SpockIR.run_stepD_bind_actionProg
#print axioms SpockIR.enabled_actionProg
#print axioms SpockIR.okOuts_forward_none
#print axioms SpockIR.PAg.forward
#print axioms SpockIR.PRel.forward
#print axioms SpockIR.runActionS_ok
#print axioms SpockIR.runActionS_rename
