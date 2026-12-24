import ModelCompose

namespace F0.Models.Tests
open Surface SourceSem

private def loc (n : Nat) : Span := ⟨n, n+1⟩
private def idAt (s : String) (n := 200) : Ident := ⟨s, loc n⟩
private def number (n : Int) : Expr := .mk (.int n) (loc 205)
private def binding (e : Expr) : ModelEntry := .const (idAt "N") e (loc 208)
private def empty : ModelEntry := .set (idAt "invariants" 210) (.mk (.seq []) (loc 211)) (loc 212)

-- Exercise the original F0 reader with a forward reference and three model levels.
private def fixture (es : List ModelEntry) (parent := "middle")
    (seed : Option Expr := none) (mid : List ModelEntry := [binding (number 2)]) : Graph :=
  let g := graph .direct
  let c : ConstItem := ⟨idAt "N", .mk (.path ⟨[idAt "Int"], loc 201⟩ []) (loc 202), seed, loc 203⟩
  let leaf := Item.model ⟨idAt "leaf", some (idAt parent), es, loc 214⟩
  let middle := Item.model ⟨idAt "middle", some (idAt "probe"), mid, loc 215⟩
  { g with models := ["leaf", "probe", "middle"]
           files := g.files.map fun f =>
             { f with ast := ⟨[.const c, leaf] ++ f.ast.items ++ [middle]⟩ } }

private def refuses (g : Graph) (why : Error) : Bool :=
  match resolve g "leaf" with
  | .error e => e == why
  | .ok _ => false

private def observed (g : Graph) (expected : Int) (requests : Nat) (policy := Policy.rust) : Bool :=
  match resolve g "leaf" policy with
  | .error _ => false
  | .ok r =>
    match r.ctx.consts with
    | [("N", .int v)] => expected == v && r.ctx.frame.requests.length == requests
    | _ => false

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def cyclic : Graph :=
  let g := fixture []
  { g with files := g.files.map fun f => { f with ast := ⟨f.ast.items.map fun
    | .model m => .model (if m.name.text == "probe" then { m with base := some (idAt "leaf") } else m)
    | i => i⟩ } }

theorem cycle : refuses cyclic .cycle = true := by decide +kernel
theorem unknown : refuses (fixture [] "absent") .unknownModel = true := by decide +kernel
theorem duplicate : refuses (fixture [empty, empty]) .duplicateEntry = true := by decide +kernel
theorem unknownBinding :
    refuses (fixture [.const (idAt "X") (number 4) (loc 216)]) .unknownConst = true := by
  decide +kernel
theorem wrongType :
    refuses (fixture [binding (.mk (.bool true) (loc 217))]) .invalid = true := by decide +kernel
theorem missing : refuses (fixture [] "middle" none []) .missingConst = true := by decide +kernel
theorem fixed : refuses (fixture [] "middle" (some (number 7))) .fixedConst = true := by
  decide +kernel

theorem inherited : observed (fixture []) 2 3 = true := by decide +kernel
theorem replaced : observed (fixture [binding (number 4)]) 4 3 = true := by decide +kernel
theorem initialized : observed (fixture [] "middle" (some (number 7)) []) 7 3 = true := by
  decide +kernel
theorem overrideDefault :
    observed (fixture [] "middle" (some (number 7))) 2 3 .overridableDefaults = true := by
  decide +kernel
theorem cleared : observed (fixture [empty]) 2 0 = true := by decide +kernel

private def locations : Bool := Id.run do
  let .ok c := compose (fixture [empty]) "leaf" | return false
  let [a, b, x, d, n] := c.positions | return false
  let .set _ (.mk (.seq []) span) _ := x.entry | return false
  return span == loc 211 && a.origin == .model "probe" 4 0 && b.origin == .model "probe" 4 1 &&
    x.origin == .model "leaf" 1 0 && d.origin == .model "probe" 4 3 &&
    n.origin == .model "middle" 5 0

theorem provenance : locations = true := by decide +kernel

private def declarationLocation : Bool := Id.run do
  let .ok c := compose (fixture [] "middle" (some (number 7)) []) "leaf" | return false
  let some ⟨.declaration 0, .const n (.mk (.int 7) v) s⟩ := c.positions.getLast? | return false
  return n.text == "N" && v == loc 205 && s == loc 203

theorem declarationOrigin : declarationLocation = true := by decide +kernel

-- Unknown settings cannot sneak through the projection as metadata.
theorem unknownSetting :
    refuses (fixture [.set (idAt "new_setting") (number 4) (loc 218)]) .invalid = true := by
  decide +kernel

-- A new spec resets inherited action and fairness slots. A child that
-- supplies its own next replaces that slot in place, even after the spec.
private def specReset : Bool := Id.run do
  let mid := [binding (number 2), ModelEntry.set (idAt "fairness") (.mk (.seq []) (loc 220)) (loc 221)]
  let spec := ModelEntry.spec ⟨[idAt "NewSpec"], loc 222⟩ (loc 223)
  let next := ModelEntry.set (idAt "next")
    (.mk (.path ⟨[idAt "State", idAt "advance"], loc 224⟩) (loc 225)) (loc 226)
  let .ok a := compose (fixture [spec] "middle" none mid) "leaf" | return false
  let .ok b := compose (fixture [spec, next] "middle" none mid) "leaf" | return false
  let rest := [Key.setting "invariants", .setting "deadlock", .binding "N", .spec]
  return a.slots.map (key ·.entry) == rest &&
    b.slots.map (key ·.entry) == .setting "next" :: rest &&
    b.slots.head?.map (·.origin) == some (.model "leaf" 1 1)

theorem newSpec : specReset = true := by decide +kernel

end F0.Models.Tests
