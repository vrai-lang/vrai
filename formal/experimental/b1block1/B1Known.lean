import B1ScopeControls

namespace B1.Controls

-- A supplied regression uses exactly the same resolver. No program name
-- or fixed positions are parameters to scope or crossing.
#eval do
  let g ← graph "known"
  let [name] := g.models | throw (IO.userError "expected one model")
  let r ← selected "known" name
  let helpers := links r .helper
  let vars := links r .lexical
  unless !helpers.isEmpty && !vars.isEmpty &&
      (helpers ++ vars).all (fun (u,d) => d < u) do
    throw (IO.userError "missing or forward lexical links")
  IO.println s!"{name} helpers={helpers} locals={vars}"

end B1.Controls
