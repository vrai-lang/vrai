import B1Compare
open B1Feas Pipeline.Lowering

-- The expected failures are part of the baseline. A bypass of either
-- challenger, even one that reports a universal success, must be visible.
#eval do
  for (bad, ids) in [([],["arms2","lt","gt","single_let","shadow","lexical"]),
                     (["invs"],["le","ge"]),
                     (["next"],["die_hard","arms3","arms6","single","nested","later",
                                 "nested_let","later_let","chain","formal","capture"])] do
    for id in ids do
      let p ← inspectPair id
      unless p.ready && failures p.lifted p.produced == bad do
        throw (IO.userError s!"unexpected raw comparison {id}")
      if id == "die_hard" then
        let .any xs := p.lifted.next | throw (IO.userError "IR arms")
        let .any [a,.any [b,.any [c,.any [d,.any [e,f]]]]] := p.produced.next
          | throw (IO.userError "produced arms")
        unless xs.length == 6 && p.produced.invs.length == 2 && p.produced.deadlock &&
            (xs.zip [a,b,c,d,e,f]).all (fun (u,v) => Alias.aeqRight p.lifted.cfg stateVars u v)
          do throw (IO.userError "arm or frame disagreement")
