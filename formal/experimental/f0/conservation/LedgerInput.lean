import F0Input

namespace Ledger
open Surface SourceSem

structure Counts where
  free : Int
  held : Int

def row (s : Counts) : Val :=
  .record "State" ["free", "held"] (.cons (.int s.free) (.cons (.int s.held) .nil))

-- Both additions are signed deltas on the original row.
structure Arm where
  free : Int
  held : Int
  site : Span

def Arm.update (a : Arm) (s : Counts) : Counts := ⟨s.free + a.free, s.held + a.held⟩

structure Candidate where
  total : Int
  freeLower : Option Int
  heldLower : Option Int

structure Program where
  start : Counts
  reserve : Arm
  cancel : Arm
  total : Int
  limit : Int
  candidate : Candidate

private def field (name : String) : Expr → Bool
  | .mk (.field (.mk .selfValue _) f) _ => f.text == name
  | _ => false

private def delta (name : String) : Expr → Option Int
  | .mk (.binary op src (.mk (.int n) _)) _ => do
    guard (field name src && inRange n)
    match op with
    | .add => return n
    | .sub => return -n
    | _ => none
  | _ => none

private def arm (guardName : String) (e : Expr) : Option Arm := do
  let .mk (.block (.mk [.require cond _] body _)) _ := e | none
  let .mk (.binary .gt src (.mk (.int 0) _)) _ := cond | none
  guard (field guardName src)
  let .mk (.struct _ [] [(f,some x),(h,some y)] none) site := body | none
  guard (f.text == "free" && h.text == "held")
  return ⟨← delta "free" x, ← delta "held" y, site⟩

-- The loaded start, branch updates and ordered requests come from the
-- graph. In particular, no stock value is inferred from the candidate.
def read (g : Graph) (candidate : Candidate) : Option Program := do
  let p ← F0.loaded g "conserved"
  let (ctx, starts) := p.val
  let fr := ctx.frame
  guard (fr.consts.isEmpty && fr.assumptions.isEmpty && !fr.deadlock.enabled)
  let [f,h] := fr.state.fields | none
  guard (f.name.text == "free" && h.name.text == "held" &&
    typeName? f.ty == some "Int" && typeName? h.ty == some "Int")
  let [.record "State" ["free","held"] (.cons (.int x) (.cons (.int y) .nil))] := starts | none
  let .mk [] (.mk (.any [] (.arms [r,c])) _) _ := fr.next.body | none
  let [(_,sum),(_,bound)] := fr.requests | none
  let .mk [] (.mk (.binary .eq (.mk (.binary .add a b) _) (.mk (.int n) _)) _) _ := sum.body
    | none
  let .mk [] (.mk (.binary .le z (.mk (.int k) _)) _) _ := bound.body | none
  guard (field "free" a && field "held" b && field "held" z && inRange n && inRange k)
  return ⟨⟨x,y⟩, ← arm "free" r, ← arm "held" c, n, k, candidate⟩

end Ledger
