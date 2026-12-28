import SymHint

open F0.V11 F0.V11.Sym

/-- Each choice must have its own evidence. Knowing that a row was chosen
fixes its own presence bit, leaving the other bit free. -/
def accepts (domain : Sv) (proof : List Nat) (body : Core := .var 0) : Bool :=
  let bit := Dom.fin [.bool false, .bool true]
  let ctx : Ctx := ⟨⟨[bit, bit], []⟩, []⟩
  let goal := fun (x : Ctx) (s : Sv) (i : Nat) =>
    (s.known x.cube).any (·.same (.int i)) &&
      (if i == 2 then (x.cube.value 0).isNone && (x.cube.value 1).isNone else
        (x.cube.value i).any (·.same (.bool true)) && (x.cube.value (1 - i)).isNone)
  check (fun _ => ⟨[], [], []⟩) goal noHoles 16 ctx [] 16 [domain]
    (.any (.var 0) (.ret body)) (.any (proof.map Cert.done))

open F0.V11.Sym.Make

/-- Exercise the choice itself on a source field. No assumptions about
the action after the choice, or about the model's invariant. -/
def checkField (dump file model : String) (field count : Nat) : IO Unit := do
  let json ← IO.Process.run { cmd := dump, args := #[s!"spock/specs/{file}.spock"] }
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  let c ← stubOf g model
  let some init := Loads.initOf g model | throw (.userError "no init")
  let (_, start) ← firstStart c init false
  let (env, t) ← IO.ofExcept (Make.stateType g model)
  let o : Options := { seq := 8, ints := 8 }
  let (shape, sk) ← IO.ofExcept ((skeleton env o.cap o.span o.seq o.ints t start "s").run {})
  let x : Ctx := ⟨⟨sk.doms.toList, sk.facts.toList⟩, []⟩
  let j : Job := {
    c, h := { anything with shape, cube := x.cube }, names := sk.names, labels := #[]
    frames := ← IO.mkRef #[], known := ← IO.mkRef #[], failed := ← IO.mkRef none
    limit := o.limit, guards := o.guards, fresh := o.fresh, piece := o.piece
    log := false, judged := none, pin := o.pin, phase := "step", own := o.own
    sets := false, divided := ← IO.mkRef none }
  let d := Core.op (.proj field) [.var 0]
  let a := Act.any d (.ret (.var 0))
  let .ok dom := sev c.base.prog x.cube 15 [shape] d | throw (.userError "no domain")
  let goal := fun (y : Ctx) (v : Sv) (_ : Case Unit) =>
    ((sMem y.cube [v, dom]).bind (Sv.truth y.cube) matches .ok true)
  let proof ← (acting running x [] 16 [shape] a).run j
  let .any kids := proof | throw (.userError s!"{file}: split on subsets before choosing a member")
  let replay := check j.T goal noHoles 16 x [] 16 [shape] a
  unless kids.length == count && replay proof && !replay (.any kids.tail) do
    throw (.userError s!"{file}: wrong choice coverage ({kids.length} rows)")
  IO.println s!"{file}::{model}: checked the choice of {count} possible elements"

def main (args : List String) : IO Unit := do
  let rows := Sv.pick [.cell 0, .lit false, .cell 1, .lit true]
    [.val (.int 0), .val (.int 9), .val (.int 1), .val (.int 2)]
  unless accepts rows [0, 1, 2] do
    throw (.userError "a choice over optional rows still requires enumerating every subset")
  for bad in [[], [0, 2], [1, 0, 2], [0, 0, 2], [0, 9, 1, 2], [0, 1, 2, 2]] do
    if accepts rows bad then throw (.userError s!"accepted wrong evidence {bad}")
  let either := Sv.pick [.any [0, 1]] [.val (.int 2)]
  unless accepts either [2] && !accepts either [] do
    throw (.userError "a disjunction fixed a particular bit or skipped its row")
  let fault := Core.op (.arith .div true 64) [.lit (.int 1), .var 0]
  let body := Core.ite (.op .eq [.var 0, .lit (.int 0)]) fault (.var 0)
  if accepts rows [0, 1, 2] body then
    throw (.userError "a present row can divide by zero")
  unless accepts (.list []) [] && accepts (.list [.val (.int 2)]) [2] do
    throw (.userError "a known domain changed")
  if accepts (.val (.int 2)) [] then throw (.userError "a non-list domain passed")
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  -- Prepares, phase 2a, and request messages, respectively.
  for name in ["small", "mc"] do checkField dump "multi_paxos" name 0 6
  checkField dump "paxos" "three_ballots" 5 6
  checkField dump "allocator_implementation" "three_clients" 5 12
