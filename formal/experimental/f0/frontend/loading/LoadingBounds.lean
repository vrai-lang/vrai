import LoadingFrame

namespace F0.Loading
open Surface SourceSem

/-- Only already evaluated constants may enter a type. In particular an
atom of the same spelling is never an integer endpoint. -/
def endpoint (ctx : Ctx) : Nat → Expr → Res Int
  | 0, _ => .gap .fuel
  | _+1, .mk (.int i) _ => checkedInt i
  | _+1, .mk (.path ⟨[x],_⟩) _ => do
    let some (.int v) := Ident.lookup x.text ctx.consts | .gap (.name x.text)
    checkedInt v
  | n+1, .mk (.unary .neg e) _ => do checkedInt (-(← endpoint ctx n e))
  | n+1, .mk (.binary op a b) s => do
    let x ← endpoint ctx n a
    let y ← endpoint ctx n b
    match op with
    | .add => checkedInt (x+y)
    | .sub => checkedInt (x-y)
    | .mul => checkedInt (x*y)
    | _ => .gap (.construct "bound operator" s)
  | _, .mk _ s => .gap (.construct "bound expression" s)

def specialize (ctx : Ctx) : Nat → TypeExpr → Res TypeExpr
  | 0, _ => .gap .fuel
  | _+1, t@(.mk (.range a b inc) s) => do
    let lo := Expr.mk (.int (← endpoint ctx 64 a)) (exprSpan a)
    let hi := Expr.mk (.int (← endpoint ctx 64 b)) (exprSpan b)
    let (l,h) ← boundOf lo hi inc
    if h < l then .gap (.construct "empty range" s) else
    -- Preserve the exact syntax of bounds already understood by SemEval.
    match boundOf a b inc with
    | .ok _ => pure t
    | _ => pure (.mk (.range lo hi inc) s)
  | n+1, .mk (.path p args) s => do pure (.mk (.path p (← mapM' (specialize ctx n) args)) s)
  | n+1, .mk (.tuple xs) s => do pure (.mk (.tuple (← mapM' (specialize ctx n) xs)) s)
  | n+1, .mk (.fnType xs t) s => do
    pure (.mk (.fnType (← mapM' (specialize ctx n) xs) (← specialize ctx n t)) s)
  | n+1, .mk (.anyTrait p xs) s => do pure (.mk (.anyTrait p (← mapM' (specialize ctx n) xs)) s)

def fields (ctx : Ctx) (fs : List FieldDecl) : Res (List FieldDecl) :=
  mapM' (fun d => do pure { d with ty := ← specialize ctx 32 d.ty }) fs

def bounds (ctx : Ctx) : Res Ctx := do
  let f := ctx.frame
  let ty := specialize ctx 32
  let aliases ← mapM' (fun (k,t) => do pure (k, ← ty t)) f.aliases
  let constTys ← mapM' (fun (k,t) => do pure (k, ← ty t)) f.constTys
  let state := { f.state with fields := ← fields ctx f.state.fields }
  let ctors ← mapM' (fun (k,cs) => do
    let cs ← mapM' (fun (c : CtorDecl) => do
      let payload ← match c.payload with
        | .none => pure Payload.none
        | .positional ts => Payload.positional <$> mapM' ty ts
        | .named ds => Payload.named <$> fields ctx ds
      pure { c with payload }) cs
    pure (k,cs)) f.ctors
  pure { ctx with frame := { f with aliases, constTys, state, ctors } }

-- Check each prefix before the frozen interpreter materializes it.
-- An unknown factor cannot be treated as one: domain can evaluate more
-- expressions than endpoint, including division.
private def overBudget (ctx : Ctx) : Nat → List Binder → Bool
  | _, [] => false
  | acc, .mk _ (.in_ (.mk (.range a z inc) _)) _ :: rest =>
    match endpoint ctx 64 a, endpoint ctx 64 z with
    | .ok l, .ok h =>
      let cost := acc * (h - l + (if inc then 1 else 0)).toNat
      decide (cost > 4096) || overBudget ctx cost rest
    | _, _ => true
  | acc, _ :: rest => overBudget ctx acc rest

def largeProduct (ctx : Ctx) : Nat → Expr → Bool
  | 0, _ => true
  | n+1, .mk k _ =>
    let exceeds := match k with
      | .any bs _ => overBudget ctx 1 bs
      | _ => false
    exceeds || (children k).any (largeProduct ctx n)

end F0.Loading
