import CanonicalQuote

namespace Frontend.ReceiverCases
open Surface SourceSem F0.Canonical

-- Check observations on a declared collection. No shape guessing from an
-- empty runtime container, and no implicit conversion of a missing key.
def observe (c : Context) (env : Env) : Expr → Res Val
  | .mk (.method r name []) s => do
    let some self := env.self | .gap (.frame "receiver")
    unless Eval.shape c.ctx.frame.state self do .gap (.frame "receiver shape")
    let .record _ ns vs := self | .gap (.frame "receiver")
    let ds ← F0.Loading.declarations c.plan c.ctx
    let readField := fun (id : Ident) => do
      let some d := stateField? c.ctx id.text | Res.gap (.name id.text)
      let some w := field id.text ns vs.toList | Res.gap (.name id.text)
      F0.Loading.valueAt c.ctx ds 32 d.ty w
      pure (d.ty,w)
    match r, name.text with
    | .mk (.field (.mk .selfValue _) id) _, "len" =>
      let (.mk (.path ⟨[ty],_⟩ [_]) _,.seq xs) ← readField id | .gap (.frame "sequence")
      unless ty.text == "Seq" do .gap (.frame "sequence")
      return .int (← checkedInt xs.toList.length)
    | .mk (.index (.mk (.field (.mk .selfValue _) id) _) key) _, "is_empty" =>
      let (ty,.map keys values) ← readField id | .gap (.frame "table")
      let some (.map kt (.set _)) := ofType c.ctx ty | .gap (.frame "table type")
      let k ← eval budget c.ctx env key
      unless ← checkValue c.ctx .range SourceSem.checkDepth kt k do .gap (.frame "index")
      let some (.set xs) := lookup k keys.toList values.toList | .gap (.construct "table key" s)
      return .bool xs.toList.isEmpty
    | _,_ => .gap (.construct "collection observation" s)
  | .mk _ s => .gap (.construct "method shape" s)

private def gap {α} : Res α → Bool | .gap _ => true | _ => false

def queue (g : Graph) : Bool := Id.run do
  let .ok c := read g "flat" | return false
  let [v] := c.starts | return false
  let some f := method? c.ctx .action "request" | return false
  let .mk (.require (.mk (.binary .lt e _) _) _ :: _) _ _ := f.body | return false
  let .mk (.method r k []) s := e | return false
  let ev := observe c ⟨[],some v,[]⟩
  return ev e == .ok (.int 0) && gap (ev (.mk (.method r {k with text := "is_empty"} []) s)) &&
    gap (observe c ⟨[],none,[]⟩ e)

def register (g : Graph) : Bool := Id.run do
  let .ok c := read g "eight" | return false
  let [v] := c.starts | return false
  let some f := method? c.ctx .fn "type_ok" | return false
  let .mk [] (.mk (.quant .all [.mk p _ _] (.mk [] (.mk (.unary .not e) _) _)) _) _ := f.body
    | return false
  let some i := patternName p | return false
  let ev := fun n => observe c ⟨[(i,.int n)],some v,[(i,some .int)]⟩ e
  return (List.range 8).all (fun n => ev n == .ok (.bool false)) && gap (ev 8)

end Frontend.ReceiverCases
