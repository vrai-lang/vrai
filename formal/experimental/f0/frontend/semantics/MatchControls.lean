import FiniteCheck

namespace SemEvalMatch.Controls
open Surface SourceSem Frontend.Finite

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def s : Span := ⟨1, 2⟩
private def idn (x : String) : Ident := ⟨x, s⟩
private def path (ns : List String) : Path := ⟨ns.map idn, s⟩
private def c : Ctx :=
  let ctx := ((F0.loaded (F0.graph .direct)).get (by decide +kernel)).val.1
  let state := {ctx.frame.state with fields := [⟨idn "x", .mk (.path (path ["Phase"]) []) s, s⟩]}
  let labels := ["A", "B"]
  let ctors : List CtorDecl := labels.map fun k => ⟨idn k, .none, s⟩
  {ctx with frame := {ctx.frame with state, variants := [("Phase", labels)], ctors := [("Phase", ctors)]}}

private def env : Env :=
  ⟨[], some (.record "State" ["x"] (.cons (.ctor "Phase" 0 .nil) .nil)), []⟩
private def x : Expr := .mk (.field (.mk .selfValue s) (idn "x")) s
private def num (z : Int) : Expr := .mk (.int z) s
private def fault : Expr := .mk (.binary .div (num 1) (num 0)) s
private def arm (ns : List String) (b : Expr) : Arm := .mk (.mk (.path (path ns)) s) b s
private def wild (b : Expr) : Arm := .mk (.mk .wild s) b s
private def action (scrutinee : Expr) (as : List Arm) : Run :=
  runExpr c env [] 32 (.mk (.match_ scrutinee as) s)

theorem nonexhaustive : plan c [] x [arm ["A"] (num 1), arm ["A"] (num 2)] |>.isNone := by
  decide +kernel

theorem wrongOwner :
    (plan c [] x [arm ["Other","A"] (num 1), wild (num 2)]).isNone = true := by decide +kernel
theorem unknownKey :
    (plan c [] x [wild (num 2), arm ["Bad"] fault]).isNone = true := by decide +kernel
theorem shadow :
    (plan c ["A"] x [arm ["A"] (num 1), wild (num 2)]).isNone = true := by decide +kernel

theorem firstWins : action x [arm ["Phase","A"] (num 1), arm ["A"] fault, wild (num 0)] =
    .done [.int 1] false := by decide +kernel
theorem wildcardWins : action x [wild (num 2), arm ["A"] fault] =
    .done [.int 2] false := by decide +kernel
theorem selectedFault : action x [arm ["B"] (num 1), arm ["A"] fault] =
    .done [] true := by decide +kernel
theorem strictWildcard : action fault [wild (num 1)] = .done [] true := by decide +kernel
theorem expressionFault :
    evalExpr c env [] 32 (.mk (.match_ fault [wild (num 1)]) s) = .fault := by decide +kernel
theorem duplicates :
    action x [arm ["A"] (.mk (.any [] (.arms [num 1,num 2,num 1,fault])) s), wild (num 0)] =
      .done [.int 1,.int 2,.int 1] true := by decide +kernel

-- Same model, policy, closure and metadata. Only the selected arm changes.
private def fixture (z : Int) : Graph :=
  let g := F0.graph .direct
  let rhs := Expr.mk (.struct (path ["State"]) [] [(idn "x", some (num z))] none) s
  let body := Expr.mk (.match_ x [.mk (.mk (.int 0) s) rhs s, wild (.mk .selfValue s)]) s
  {g with files := g.files.map fun f => {f with ast := ⟨f.ast.items.map fun
    | .impl i => .impl { i with items := i.items.map fun fn =>
        if fn.name.text == "next" then {fn with body := .mk [] body s} else fn }
    | item => item⟩}}

private def w : Witness := ⟨policy, [], [F0.row 0, F0.row 2], none⟩
theorem original : verify (fixture 2) "probe" w = true := by decide +kernel
theorem tamperedSpec : verify (fixture 1) "probe" w = false := by decide +kernel
theorem tamperedPolicy :
    verify (fixture 2) "probe" {w with policy := "last-arm"} = false := by decide +kernel

end SemEvalMatch.Controls
