import Surface.Syntax

/- Synthetic raw Surface inputs for plain checking and independent source induction.
   Locations are node labels, not byte offsets from the Rust parser. -/
namespace F0
open Surface

inductive Shape | direct | methods
inductive Scenario | bounded | weak | overflow | unsupported | separate | badStart

private def loc (i : Nat) : Span := ⟨i, i+1⟩
private def ident (i : Nat) (s : String) : Ident := ⟨s, loc i⟩
private def nameAt (i : Nat) (s : String) : Path := ⟨[ident i s], loc i⟩
private def ty (i : Nat) (s : String) : TypeExpr := .mk (.path (nameAt i s) []) (loc i)
private def num (i : Nat) (z : Int) : Expr := .mk (.int z) (loc i)
private def scalar (i : Nat) (op : BinaryOp) (z : Int) : Expr :=
  let x : Expr := .mk (.field (.mk .selfValue (loc (i+1))) (ident (i+2) "x")) (loc (i+3))
  .mk (.binary op x (num (i+4) z)) (loc i)
private def state (i : Nat) (rhs : Expr) : Expr :=
  .mk (.struct (nameAt (i+1) "State") [] [(ident (i+2) "x", some rhs)] none) (loc i)
private def invoke (i : Nat) (s : String) : Expr :=
  .mk (.method (.mk .selfValue (loc (i+1))) (ident (i+2) s) []) (loc i)
private def fn (i : Nat) (k : FnKind) (s : String) (rhs : Expr) : FnItem :=
  let recv := if s == "init" then none else some (SelfParam.mk .move (loc (i+1)))
  ⟨false, k, ident i s, recv, [], ty (i+2) (if k == .action then "State" else "Bool"),
    .mk [] rhs (loc (i+3)), loc (i+4), []⟩
private def member (i : Nat) (s : String) : Expr :=
  .mk (.path ⟨[ident (i+1) "State", ident (i+2) s], loc i⟩) (loc i)
private def setting (i : Nat) (s : String) (rhs : Expr) : ModelEntry :=
  .set (ident (i+1) s) rhs (loc i)

-- The reset arm is the only expression changed in the overflow control.
-- Removing the third request leaves 1 admissible, with a bad successor 3.
def graph (shape : Shape) (which : Scenario := .bounded) : Graph :=
  let reset := state 30 (match which with
    | .overflow => scalar 33 .add 9223372036854775807
    | _ => num 33 0)
  let op : BinaryOp := match which with | .unsupported => .sub | _ => .add
  let advance := state 50 (scalar 53 op 2)
  let (helpers, yes, no) := match shape with
    | .direct => ([], reset, advance)
    | .methods => ([fn 20 .action "reset" reset, fn 40 .action "advance" advance],
        invoke 80 "reset", invoke 90 "advance")
  let body := Expr.mk (.if_ (scalar 70 .eq 2) (.mk [] yes (loc 75))
    (some (.mk (.block (.mk [] no (loc 76))) (loc 77)))) (loc 78)
  let start := match which with | .badStart => 1 | _ => 0
  let methods := [fn 10 .action "init" (state 15 (num 18 start))] ++ helpers ++
    [fn 60 .action "next" body, fn 100 .fn "lower" (scalar 105 .ge 0),
     fn 110 .fn "upper" (scalar 115 .le 2), fn 120 .fn "skipOne" (scalar 125 .ne 1)]
  let requests := [member 150 "lower", member 153 "upper"] ++
    match which with | .weak | .separate => [] | _ => [member 156 "skipOne"]
  let settings := [setting 130 "init" (member 132 "init"), setting 135 "next" (member 137 "next"),
    setting 140 "invariants" (.mk (.seq requests) (loc 142)),
    setting 143 "deadlock" (.mk (.bool true) (loc 145))] ++
    match which with
    | .separate => [setting 170 "inductive" (.mk (.seq [member 173 "skipOne"]) (loc 172))]
    | _ => []
  let items := [Item.struct ⟨ident 1 "State", [], [⟨ident 2 "x", ty 3 "Int", loc 4⟩], [], loc 5⟩,
    .impl ⟨[], [], none, [], ident 6 "State", [], methods, loc 7⟩,
    .model ⟨ident 160 "probe", none, settings, loc 161⟩]
  ⟨"probe.spock", ".", ["probe"], [], [⟨"probe.spock", none, ⟨items⟩⟩]⟩
end F0
