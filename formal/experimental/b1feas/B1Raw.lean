import B1Compare
open B1Feas Pipeline.Lowering

-- The expected failures are part of the baseline. A bypass of either
-- challenger, even one that reports a universal success, must be visible.
#eval do
  for (bad, ids) in [([],["bare","arms2","arms_left","arms_right","lt","gt","single_let",
                         "shadow","lexical"]),
                     (["invs"],["le","ge","call_pred"]),
                     (["next"],["die_hard","arms1","arms3","arms6","arms40","call_guard",
                                 "single","nested","later",
                                 "nested_let","later_let","chain","formal","capture"])] do
    for id in ids do
      let p ← inspectPair id
      unless p.ready && failures p.lifted p.produced == bad do
        throw (IO.userError s!"unexpected raw comparison {id}")
      if id == "arms1" then
        let .any [a] := p.lifted.next | throw (IO.userError "singleton erased in lift")
        let .ret _ := p.produced.next | throw (IO.userError "singleton retained by producer")
        unless Alias.aeqRight p.lifted.cfg stateVars a p.produced.next do
          throw (IO.userError "singleton payload mismatch")
      if id == "die_hard" then
        let .any xs := p.lifted.next | throw (IO.userError "IR arms")
        let .any [a,.any [b,.any [c,.any [d,.any [e,f]]]]] := p.produced.next
          | throw (IO.userError "produced arms")
        unless xs.length == 6 && p.produced.invs.length == 2 && p.produced.deadlock &&
            (xs.zip [a,b,c,d,e,f]).all (fun (u,v) => Alias.aeqRight p.lifted.cfg stateVars u v)
          do throw (IO.userError "arm or frame disagreement")

-- Use the original profile with a valid strict invocation in both cases.
-- A successful comparison alone gives no Scope binding for Die Hard.
#eval do
  for (id,name) in [("bare","probe"),("die_hard","die_hard")] do
    let g ← IO.ofExcept (Surface.decodeGraph (← readJson s!"{id}/graph.json"))
    let call : Scope.Invocation := ⟨name,[("experimental-certified-run",""),
      ("experimental-require-certification",""),("model",name),("root",".")]⟩
    let lim := F0029.RustSearch.limits
    match id, Scope.classifyInput lim g call, Scope.admitted lim g call with
    | "bare", .inScope _, some b =>
      unless b.mode == Scope.Mode.engineLinked do throw (IO.userError "wrong Scope mode")
    | "die_hard", .refused r, none =>
      unless r == Scope.Refusal.declaration "min" ⟨315,378⟩ && r.rank == 6 do
        throw (IO.userError s!"unexpected refusal {repr r}")
      IO.println s!"profile 0 refused {repr r} rank={r.rank}"
    | _, _, _ => throw (IO.userError s!"unexpected profile 0 decision for {id}")
