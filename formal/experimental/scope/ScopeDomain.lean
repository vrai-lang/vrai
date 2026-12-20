import ScopeControls
import Surface.Check.Model

/-!
# The classification over the plain checker's domain

The domain of the fragment is every graph and model the plain, non-recording checker
accepts. The classifier reads none of the checker state: the premise only fixes the domain.
The checks at the end confirm that each named witness is in that domain.
-/

namespace Scope
open Surface

theorem classify_checked {g : Graph} {m : String} {p : Check.St} (lim : Limits)
    (opts : List (String × String)) (_hc : Check.checkModel g m false = .ok p) :
    (InScope lim g ⟨m, opts⟩ ↔ ¬ ∃ r, SourceWitnessed lim g ⟨m, opts⟩ r) ∧
    (InScope lim g ⟨m, opts⟩ ∨ ∃ r, SourceFirst lim g ⟨m, opts⟩ r ∧
      ∀ r', SourceFirst lim g ⟨m, opts⟩ r' → r' = r) :=
  scope_classify lim g ⟨m, opts⟩

namespace Controls
open Fixtures

def plain (s m : String) : Bool :=
  match graph s with
  | some g => (Check.checkModel g m false).toOption.isSome
  | none => false

#guard plain lostUpdate "two_procs" && plain lostUpdate "one_proc"
#guard plain helperBound "bins" && plain helperForward "bins"
#guard plain lifts "lifts" && plain localLet "counters" && plain bindings "bounded"
#guard plain payload "modes" && plain setsField "sets" && plain setsLocal "sets" && plain setsInts "sets"
#guard plain guarded "guarded" && plain publish "workers" && plain setsMeet "sets" && plain setsLen "sets"
#guard plain aliasComputed "computed" && plain topFn "topfn" && plain seqBool "flags"
#guard plain genericTwo "cells" && plain pushOrder "pushes" && plain subShapes "shapes"
#guard plain guarded "exposed"
#guard plain constDiff "m" && plain constUnion "m" && plain constVariant "m" && plain genericSet "m"
#guard plain genericSub "m" && plain seqBoolLit "m" && plain seqSeq "m"
-- The displaced entry passes the plain checker, so its exclusion is a scope fact.
#guard match mutate lostUpdate "two_procs" swap with
  | some g => (Check.checkModel g "two_procs" false).toOption.isSome
  | none => false

end Controls
end Scope
