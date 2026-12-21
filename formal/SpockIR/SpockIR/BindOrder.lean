import SpockIR.Eval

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

-- CP4 red baseline. Remove the three expected-error wrappers and this old-result
-- check together when changing stepD. The inner guards specify the target behavior.
#guard exhaustive (run callee divide) == overflow &&
  events (run callee forward 3) == [overflow] && events (run callee forward) == [overflow]

-- The first continuation faults before the second callee branch.
/--
error: Expression
  exhaustive (run callee divide) == "undefined: division by zero"
did not evaluate to `true`
-/
#guard_msgs in
#guard exhaustive (run callee divide) == "undefined: division by zero"

-- require enabled(self.wrap()) succeeds on the first continued yield.
/--
error: Expression
  events (run callee forward 3) == ["yield 9223372036854775807"]
did not evaluate to `true`
-/
#guard_msgs in
#guard events (run callee forward 3) == ["yield 9223372036854775807"]

-- A later callee fault remains observable *after* the continued prefix.
/--
error: Expression
  events (run callee forward) == ["yield 0", overflow]
did not evaluate to `true`
-/
#guard_msgs in
#guard events (run callee forward) == ["yield 0", overflow]

end SpockIR.BindOrder
