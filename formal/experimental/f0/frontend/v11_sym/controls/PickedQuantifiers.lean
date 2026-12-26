import SymHint

open F0.V11 F0.V11.Sym F0.V11.Sym.Make

/-- Count declared conjuncts discharged on a domain whose occupancy is unknown. -/
partial def decided (prog : Prog) (cube : Cube) (p : Sv) : Core → Nat
  | .ite a b (.lit (.bool false)) => decided prog cube p a + decided prog cube p b
  | e@(.all d _) =>
    let ev := sev prog cube budget [p]
    match ev d with
    | .ok s@(.pick ..) =>
      if (s.elems cube).isNone && (ev e matches .ok (.val (.bool true))) then 1 else 0
    | _ => 0
  | _ => 0

def check (dump file model : String) : IO Nat := do
  let json ← IO.Process.run { cmd := dump, args := #[s!"spock/specs/{file}.spock"] }
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  let c ← stubOf g model
  let some init := Loads.initOf g model | throw (.userError "no init")
  let (_, start) ← firstStart c init false
  let (env, t) ← IO.ofExcept (Make.stateType g model)
  let o : Options := { seq := 8, ints := 8 }
  let (p, sk) ← IO.ofExcept ((skeleton env o.cap o.span o.seq o.ints t start "s").run {})
  let cube : Cube := ⟨sk.doms.toList, sk.facts.toList⟩
  let prog := c.base.prog
  let es := c.base.invariants.filterMap (nth prog.funcs)
  let n := (es.map (decided prog cube p)).sum
  IO.println s!"{file}::{model} discharged {n} quantified conjuncts on symbolic domains"
  return n

def main (args : List String) : IO Unit := do
  let [dump] := args | throw (.userError "expected surface_ast_dump")
  let counts ← ["fast_paxos", "simplified_paxos"].mapM fun file => check dump file "four_replicas"
  unless counts.all (· > 0) do throw (.userError "quantified conjuncts still split on occupancy")
  let c : Cube := ⟨[.fin [.bool false, .bool true]], []⟩
  let domain := Sv.pick [.cell 0] [.val (.int 42)]
  let over := fun all (r : Sr) =>
    sOver c all (fun _ e => match e with | .var 0 => .ok domain | _ => r) [] (.var 0) (.var 1)
  for all in [false, true] do
    let .ok (.val (.bool b)) := over all (.ok (bool all)) | throw (.userError "asked for occupancy")
    unless b == all do throw (.userError "wrong quantifier result")
    for r in [(.fault : Sr), .ok (bool (!all)), .need .stuck] do
      let .need (.split 0) := over all r | throw (.userError "an optional row decided the result")
