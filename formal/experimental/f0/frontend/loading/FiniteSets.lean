import LoadingStart

/- Experimental expression checks only. No import from the frozen reader. -/
namespace F0.Loading.FiniteSets
open SourceSem Surface

-- Restrict to scalar carriers. Check range cardinality before materialization.
def carrier (ctx : Ctx) (t : TypeExpr) (limit : Nat) : Res (List Val) := do
  let ty := match typeName? t with
    | some name => (Ident.lookup name ctx.frame.aliases).getD t
    | none => t
  let resolved ← specialize ctx 32 ty
  if let .mk (.range lo hi inc) _ := resolved then
    let (a,b) ← boundOf lo hi inc
    unless (b - a + 1).toNat ≤ limit do .gap (.frame "carrier budget")
  let xs ← typeDomain ctx resolved
  unless xs.length ≤ limit && !xs.isEmpty && xs.all (scalarKey · |>.isSome) &&
      canon xs == some xs do .gap (.frame "finite scalar carrier")
  return xs

-- Exactly the total identity comprehension. A filter, a different name or
-- a second binder needs its own semantics and may never be discarded.
def identity (ctx : Ctx) : Expr → Res Val
  | .mk (.setOf (.mk (.path ⟨[x],_⟩) _) [.mk p (.type t) _] none) s => do
    unless patternName p == some x.text do .gap (.construct "set binder" s)
    return .set (.ofList (← carrier ctx t 4096))
  | .mk _ s => .gap (.construct "set comprehension" s)

-- k-subsets in lexicographic order within each size, as in Heap::subset_at.
def choose : List Val → Nat → List (List Val)
  | _, 0 => [[]]
  | [], _+1 => []
  | x::xs, k+1 => (choose xs k).map (x :: ·) ++ choose xs (k+1)

def subsets (ctx : Ctx) (prior : Nat) : TypeExpr → Res (List Val)
  | .mk (.path ⟨[name],_⟩ [t]) s => do
    unless name.text == "Set" do .gap (.construct "set type" s)
    let xs ← carrier ctx t 12
    unless 0 < prior && prior * 2 ^ xs.length ≤ 4096 do .gap (.frame "binder budget")
    return ((List.range (xs.length+1)).flatMap (choose xs)).map fun ys => .set (.ofList ys)
  | .mk _ s => .gap (.construct "set type" s)

-- Probe the first unsupported constant with exactly its preceding bindings.
-- This does not construct a new frame or assert successful initialization.
def first (fr : Frame) (acc : List (String × Val)) :
    List (String × Nat × Expr) → Res (String × Val)
  | [] => .gap (.frame "no blocked constant")
  | (k,i,e)::rest =>
    match evalConsts fr acc [(k,i,e)] with
    | .inr ctx => first fr ctx.consts rest
    | .inl (.gap (.construct "expression" _)) => do
      let ctx : Ctx := ⟨fr,acc⟩
      let some t := Ident.lookup k fr.constTys | .gap (.name k)
      let v ← identity ctx e
      let ty ← specialize ctx 32 (← expand fr.aliases 32 t)
      let some vt := ofType ctx ty | .gap (.frame "set destination")
      unless ← checkValue ctx .range SourceSem.checkDepth vt v do .gap (.frame "set range")
      return (k,v)
    | _ => .gap (.frame "prior constant")

end F0.Loading.FiniteSets
