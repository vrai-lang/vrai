import ScalarCompile
import SurfaceQuote

namespace B1.V1.Receiver.Extension.Controls
open Surface

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- The Ops runner checks both the source bytes and the inventory dump.
elab "originalGraph%" : term => do
  F0029.quoteGraph (← IO.FS.readFile "graph.json")

def graph : Graph := originalGraph%

private def update (f : FnItem) (name : String) : Option Expr := do
  let .mk [.require _ _] (.mk (.struct _ [] [(key,some rhs)] (some (.mk .selfValue _))) _) _ :=
    f.body | none
  guard (key.text == name)
  return rhs

private def original : Option (Lex.Env × Expr × Expr × Expr) := do
  let [file] := graph.files | none
  let [.struct st,.impl methods,.model _] := file.ast.items | none
  let [_,p,c,_,inv] := methods.items | none
  guard ([p.name.text,c.name.text,inv.name.text] == ["producer_step","consumer_step","inv"])
  let .mk [] pred _ := inv.body | none
  let fs ← st.fields.mapM fun f => do
    return Lex.Binder.mk f.name.text f.name.span (← Lex.column f.ty)
  return (⟨st.name.text,fs,[],[],true⟩,← update p "p",← update c "c",pred)

private def accepted (env : Lex.Env) (e : Expr) (kind : Lex.Kind) (keys : List String) : Bool :=
  match Extension.read env [] true 127 e with
  | none => false
  | some (v,q) => v.kind == kind && v.uses.map (·.target.name) == keys &&
    within (total env.fields.length 0 [q]) &&
    (measure [] 127 false true e).isNone

theorem original_admission : (original.any fun (env,p,c,inv) =>
    accepted env p .int ["p"] && accepted env c .int ["c"] &&
    accepted env inv .flag ["p","c"]) = true := by decide +kernel

private def lit (i : Int) : Expr := .mk (.int i) default
private def member (i j : Int) : Expr :=
  .mk (.binary .in_ (lit 5) (pair i j default default default)) default
private def admitted (e : Expr) (depth := 8) :=
  (Extension.read ⟨"Other",[],[],[],true⟩ [] true depth e).isSome

example : admitted (member 6 5) = true ∧ admitted (member 5 5) = true ∧
    admitted (member 5 5) 2 = false ∧ admitted (member 0 9223372036854775808) = false ∧
    admitted (.mk (.binary .and (lit 1) (member 1 2)) default) = false ∧
    admitted (.mk (.binary .rem (member 0 1) (lit 2)) default) = false ∧
    admitted (.mk (.binary .in_ (lit 1) (.mk (.set [lit 0,.mk (.bool true) default]) default))
      default) = false := by decide +kernel

-- A zero divisor is a checked fault, never a reason to reject syntax.
private def bad := Expr.mk (.binary .rem (lit 7) (lit 0)) default
private def guarded (i : Int) := Expr.mk (.binary .and (member i i)
  (.mk (.binary .in_ bad (pair 0 1 default default default)) default)) default

example : admitted (guarded 4) = true ∧ admitted (guarded 5) = true := by decide +kernel
example (ctx s) : SourceSem.eval 10 ctx s (guarded 4) = .ok (.bool false) := by rfl
example (ctx s) : SourceSem.eval 10 ctx s (guarded 5) = .fault := by rfl

#print axioms B1.V1.Receiver.Extension.compile
#print axioms original_admission

end B1.V1.Receiver.Extension.Controls
