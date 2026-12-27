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
  -- Neither a known prefix nor a known suffix can decide the whole list.
  let rows := Sv.pick [.lit true, .cell 0, .lit false, .lit true] [bool true, bool false, bool false, bool true]
  unless (rows.elems c).isNone do throw (.userError "lost an undecided row")
  let some [.val (.bool true), .val (.bool false), .val (.bool true)] := rows.elems (c.fix 0 (.bool true))
    | throw (.userError "present row missing or reordered")
  let some [.val (.bool true), .val (.bool true)] := rows.elems (c.fix 0 (.bool false))
    | throw (.userError "absent row retained")
  let sparse := Sv.pick [.lit false, .lit false, .cell 0] [bool true, bool true, bool false]
  unless (sparse.elems c).isNone do throw (.userError "absent rows hid an undecided tail")
  let some [] := sparse.elems (c.fix 0 (.bool false)) | throw (.userError "retained an absent row")
  let marked : Cube := ⟨[.fin [.bool false], .fin [.bool true], .mark 0 [.bool false]], []⟩
  let mixed := Sv.pick [.cell 1, .cell 2, .cell 0, .cell 0, .any [0, 1]]
    ([1, 2, 3, 4, 5].map fun i => .val (.int i))
  let some [.val (.int 1), .val (.int 2), .val (.int 5)] := mixed.elems marked
    | throw (.userError "wrong rows after a mark, repeated cell or backward lookup")
  let partialRows := Sv.pick [.cell 3, .cell 2, .cell 0, .cell 0, .any [0, 1], .cell 1]
    ([1, 2, 3, 4, 5].map fun i => .val (.int i))
  let unknown := { marked with doms := marked.doms ++ [.fin [.bool false, .bool true]] }
  let some [(.cell 3, .val (.int 1)), (.lit true, .val (.int 2)), (.lit false, .val (.int 3)),
      (.lit false, .val (.int 4)), (.lit true, .val (.int 5))] := partialRows.items unknown
    | throw (.userError "undecided rows lost a guard or changed order")
  let leadingFalse := Sv.pick [.lit false, .cell 0, .lit true] [bool true, bool false, bool true]
  let some [(.lit false, _), (.cell 0, _), (.lit true, _)] := leadingFalse.items c
    | throw (.userError "an unknown guard lost the earlier false row")
  let some [(.lit true, .val (.bool true))] := leadingFalse.items (c.fix 0 (.bool false))
    | throw (.userError "an absent row survived all decisions")
  let domain := Sv.pick [.cell 0] [.val (.int 42)]
  let over := fun all (r : Sr) =>
    sOver c all (fun _ e => match e with | .var 0 => .ok domain | _ => r) [] (.var 0) (.var 1)
  for all in [false, true] do
    let .ok (.val (.bool b)) := over all (.ok (bool all)) | throw (.userError "asked for occupancy")
    unless b == all do throw (.userError "wrong quantifier result")
    for r in [(.fault : Sr), .ok (bool (!all)), .need .stuck] do
      let .need (.split 0) := over all r | throw (.userError "an optional row decided the result")
