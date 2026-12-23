import ExpandedCheck

namespace ExpandedControls
open Surface SourceSem ExpandedMatch
set_option maxRecDepth 16384

private def s : Span := ⟨1,2⟩
private def idn (k : String) : Ident := ⟨k,s⟩
private def path (k : String) : Path := ⟨[idn k],s⟩
private def ref (k : String) : Expr := .mk (.path (path k)) s
private def num (z : Int) : Expr := .mk (.int z) s
private def ty (k : String) : TypeExpr := .mk (.path (path k) []) s
private def interval (inc : Bool) : TypeExpr := .mk (.range (num 1) (num 2) inc) s
private def mapTy (v : TypeExpr) : TypeExpr := .mk (.path (path "Map") [interval true,v]) s
private def state (v : Val) := Val.record "State" ["x"] (.cons v .nil)
private def fieldCtx (t : TypeExpr) : Ctx :=
  let c := ((F0.loaded (F0.graph .direct)).get (by decide +kernel)).val.1
  let st := { c.frame.state with fields := [⟨idn "x",t,s⟩] }
  { c with frame := {c.frame with state := st} }

private def slot (v : TypeExpr) (k w : Int) :=
  ExpandedSystem.generated (fieldCtx (mapTy v)).frame
    (state (.map (.cons (.int k) .nil) (.cons (.int w) .nil)))

theorem keyOnly : slot (ty "Int") 2 99 = .ok (some (.verdict .holds)) := by decide +kernel
theorem lowKey : slot (ty "Int") 0 0 = .ok (some (.verdict .fails)) := by decide +kernel
theorem highKey : slot (ty "Int") 3 0 = .ok (some (.verdict .fails)) := by decide +kernel
theorem valueBound : slot (interval false) 1 2 = .ok (some (.verdict .fails)) := by decide +kernel
theorem unreadValue : (match slot (ty "Unknown") 1 1 with | .gap _ => true | _ => false) =
    true := by decide +kernel

private def x := Expr.mk (.field (.mk .selfValue s) (idn "x")) s
private def tableEnv : Env := ⟨[],some (state (.map (.cons (.int 1) .nil) (.cons (.int 1) .nil))),[]⟩
private def missing (e : Expr) : Bool :=
  match eval 32 (fieldCtx (mapTy (ty "Int"))) tableEnv e with
  | .gap (.construct "table key" _) => true
  | _ => false
theorem badLookup : missing (.mk (.index x (num 3)) s) := by decide +kernel
theorem badUpdate : missing (.mk (.method x (idn "update")
    [.mk none (num 3),.mk none (num 1)]) s) := by decide +kernel

private def variant (payload : Payload) : Ctx :=
  let c := fieldCtx (ty "Phase")
  let ds : List CtorDecl := [⟨idn "A",.none,s⟩,⟨idn "B",payload,s⟩]
  { c with frame := {c.frame with variants := [("Phase",["A","B"])], ctors := [("Phase",ds)]} }
private def pat (k : String) : Pattern := .mk (.path (path k)) s
private def orExpr (ns : List String) :=
  Expr.mk (.match_ x [.mk (.mk (.or (ns.map pat)) s) (num 1) s]) s
theorem orComplete : (rewrite (variant .none) [] 8 (orExpr ["A","B"])).isSome := by decide +kernel
theorem orIncomplete : (rewrite (variant .none) [] 8 (orExpr ["A","A"])).isNone := by decide +kernel
theorem orWrong : (rewrite (variant .none) [] 8 (orExpr ["A","C","B"])).isNone := by decide +kernel

private def c := variant (.named [⟨idn "i",interval true,s⟩])
private def top := Arm.mk (pat "A") (num 0) s
private def arm (k l : String) (e : Expr) : Arm :=
  .mk (.mk (.named (path k) [(idn l,none)] false) s) e s
private def payload := arm "B" "i" (ref "i")
private def test (z : Int) : Res Val := do
  let some d := lower c | .gap .fuel
  let some e := rewrite c [] 8 (.mk (.match_ x [top,payload,arm "B" "i" (num 9)]) s) | .gap .fuel
  let env : Env := ⟨[],some (state (.ctor "Phase" 1 (.cons (.int z) .nil))),[]⟩
  eval 64 d env e

theorem namedFirst : test 2 = .ok (.int 2) := by decide +kernel
theorem namedOutside : (match test 3 with | .gap (.construct ..) => true | _ => false) =
    true := by decide +kernel
theorem namedIncomplete : (named c [] x [top]).isNone := by decide +kernel
theorem namedWrong : (named c [] x [top,arm "C" "i" (num 1)]).isNone := by decide +kernel
theorem namedField : (named c [] x [top,arm "B" "j" (num 1)]).isNone := by decide +kernel

private def comprehension (k : String) (bound : List String) :=
  let env := { c with frame := { c.frame with domains := [("D",["a"])] } }
  let rhs := Expr.mk (.setOf (ref k) [.mk (pat "i") (.type (ty "D")) s] none) s
  guardExpr env bound (.mk (.binary .eq x rhs) s)

theorem literalDomain : (comprehension "i" []).isSome := by decide +kernel
theorem wrongBinder : (comprehension "x" []).isNone := by decide +kernel
theorem shadowedAtom : (comprehension "i" ["a"]).isNone := by decide +kernel
end ExpandedControls
