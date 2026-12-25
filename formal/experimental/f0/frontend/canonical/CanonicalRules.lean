import Canonical
import F0Graph

namespace F0.Canonical.Rules
open Surface SourceSem
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
set_option Elab.async false

private def base := ((read (F0.graph .direct) "probe").toOption.get (by decide +kernel))
private def s : Span := ⟨1,2⟩
private def idn (k : String) : Ident := ⟨k,s⟩
private def path (k : String) : Path := ⟨[idn k],s⟩
private def ref (k : String) : Expr := .mk (.path (path k)) s
private def num (z : Int) : Expr := .mk (.int z) s
private def ty (k : String) : TypeExpr := .mk (.path (path k) []) s
private def interval : TypeExpr := .mk (.range (num 1) (num 2) true) s
private def selfE : Expr := .mk .selfValue s
private def fld (e : Expr) (k : String) : Expr := .mk (.field e (idn k)) s
private def call (e : Expr) (k : String) (args : List Expr := []) : Expr :=
  .mk (.method e (idn k) (args.map (.mk none ·))) s
private def gap {α} : Res α → Bool | .gap _ => true | _ => false
private def state (v : Val) : Val := .record "State" ["x"] (.cons v .nil)
private def focus (t : TypeExpr) : Context :=
  let fr := base.ctx.frame
  let st := {fr.state with fields := [⟨idn "x",t,s⟩]}
  let step := {fr.next with body := .mk [] selfE s}
  {base with ctx := {base.ctx with frame := {fr with state := st, next := step, requests := []}}}

private def table (v : TypeExpr) := focus (.mk (.path (path "Map") [interval,v]) s)
private def row (k v : Int) := state (.map (.cons (.int k) .nil) (.cons (.int v) .nil))

theorem tableSlot :
    gap (diagnose (table interval).ctx (row 1 1)) ∧
    (table (ty "Int")).diagnostic (row 2 7) = .ok none ∧
    (table interval).diagnostic (row 0 1) = .ok (some (.predicateFalse 0)) ∧
    (table interval).diagnostic (row 3 1) = .ok (some (.predicateFalse 0)) ∧
    (table interval).diagnostic (row 1 3) = .ok (some (.predicateFalse 0)) ∧
    gap ((table (ty "Missing")).diagnostic (row 1 1)) := by decide +kernel

private def runExpr (env : Env) (e : Expr) :=
  Eval.value base.ctx [base.ctx.frame.state] 64 env e
private def receiver (v : Val) := (Env.mk [] (some (state (.int 0))) []).bind "other" v (some .state)
private def other := receiver (state (.int 3))

theorem receiverOrder :
    runExpr other (call (ref "other") "upper") = .ok (.bool false) ∧
    runExpr other (call selfE "upper") = .ok (.bool true) ∧
    gap (runExpr (receiver (.record "Wrong" ["x"] (.cons (.int 0) .nil))) (call (ref "other") "upper")) ∧
    gap (runExpr other (call (ref "other") "upper" [num 3])) ∧
    gap (runExpr other (call (ref "other") "next")) ∧
    gap (runExpr other (call (num 1) "upper")) := by decide +kernel

private def st : StructItem := ⟨idn "Inner",[],[⟨idn "y",interval,s⟩],[],s⟩
private def ctx := (focus (ty "Inner")).ctx
private def inner (z : Int) := Val.record "Inner" ["y"] (.cons (.int z) .nil)
private def get (v : Val) (name : String) :=
  Eval.value ctx [st] 32 ⟨[],some (state v),[]⟩ (fld (fld selfE "x") name)

theorem nested :
    get (inner 1) "y" = .ok (.int 1) ∧ gap (get (inner 1) "z") ∧
    gap (get (.record "Other" ["y"] (.cons (.int 1) .nil)) "y") ∧
    gap (get (.record "Inner" ["y"] (.cons (.bool false) .nil)) "y") ∧
    Eval.generated ctx [st] (state (inner 3)) = .ok (some (.verdict .fails)) ∧
    gap (Eval.unpack ctx [st] other (path "Inner") [] (inner 1)) ∧
    gap (Eval.unpack ctx [st] other (path "Inner") [(idn "z",none)] (inner 1)) ∧
    gap (Eval.record ctx [st] other (runExpr other) (path "Inner") [] (some selfE) s) ∧
    gap (Eval.record ctx [st] other (runExpr other) (path "Inner")
      [(idn "y",some (num 1)),(idn "y",some (num 2))] none s) := by decide +kernel

private def setE (xs : List Expr) := Expr.mk (.set xs) s
private def minus (a b : Expr) := Expr.mk (.binary .sub a b) s
private def one := setE [num 1]
private def seqE := Expr.mk (.seq [num 1]) s
private def boolE := Expr.mk (.bool true) s

theorem collections :
    runExpr other (minus (setE [num 2,num 1,num 2]) one) = .ok (.set (.cons (.int 2) .nil)) ∧
    runExpr other (minus one one) = .ok (.set .nil) ∧
    runExpr other (minus (num 1) (num 2)) = .ok (.int (-1)) ∧
    gap (runExpr other (minus one (setE [boolE]))) ∧
    gap (runExpr other (minus one seqE)) ∧
    runExpr other (call one "is_empty") = .ok (.bool false) ∧
    gap (runExpr other (call one "is_empty" [num 0])) ∧
    gap (runExpr other (call one "push" [num 0])) ∧
    runExpr other (call seqE "push" [num 2]) = .ok (.seq (.cons (.int 1) (.cons (.int 2) .nil))) ∧
    gap (runExpr other (call seqE "push" [boolE])) := by decide +kernel

private def mapping := other.bind "m" (.map (.cons (.int 1) .nil) (.cons (.bool true) .nil))
  (some (.map .int .bool))
private def diffDomain (binder : String) :=
  let c := {base.ctx with frame := {base.ctx.frame with domains := [("D",["a","b"])]}}
  let domain := Expr.mk (.setOf (ref "j") [.mk (.mk (.path (path binder)) s) (.type (ty "D")) s] none) s
  Eval.value c [] 32 other (minus domain (setE [ref "a"]))

theorem domains :
    diffDomain "j" = .ok (.set (.cons (.atom "D" 1) .nil)) ∧ gap (diffDomain "k") ∧
    gap (runExpr mapping (call (ref "m") "update" [num 2,boolE])) ∧
    gap (runExpr mapping (call (ref "m") "update" [num 1,num 0])) ∧
    gap (runExpr other (.mk (.call (ref "missing") []) s)) ∧
    gap (runExpr other (.mk (.quant .all [.mk (.mk (.path (path "i")) s) (.type (ty "Bad")) s]
      (.mk [] boolE s)) s)) ∧
    gap (runExpr other (.mk (.method selfE (idn "upper") [.mk (some (idn "bad")) boolE]) s)) ∧
    Eval.value base.ctx [] 0 other selfE = .gap .fuel := by decide +kernel

end F0.Canonical.Rules
