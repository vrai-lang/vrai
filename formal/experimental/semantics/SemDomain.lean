import SemSystem
import ScopeClassify
import Surface.Check.Model

/-!
# The domain of a certified finite claim (#531, #580)

`Safe` is defined for every graph and model, but it is claimed only inside a domain: graphs
and models the plain, non-recording checker accepts and the scope classifier admits. Outside
that domain `Safe` means nothing. This module states the claim with that domain in its
hypotheses, so the trust boundary is read from the statement: the plain checker's
acceptance, the classifier's admission, and the semantics' own `Safe`, each a separate
premise.

It imports the checker and the classifier, so it sits outside the semantics' firewalled core
and is built only on a scratch path where the classifier and the semantics are already
built. It imports no fixture or control module.
-/

namespace SourceSem.Domain
open Surface

/-- The joint finite claim for one invocation: the graph is in the plain checker's domain,
the classifier admits it, no source witness puts it out of scope, and every reachable state
of the selected model is free of mandatory failures and gaps. -/
structure FiniteClaim (lim : Scope.Limits) (g : Graph) (m : String) (opts : List (String × String)) :
    Prop where
  inCheckerDomain : ∃ p, Check.checkModel g m false = .ok p
  admitted : Scope.InScope lim g ⟨m, opts⟩
  unwitnessed : ¬ ∃ r, Scope.SourceWitnessed lim g ⟨m, opts⟩ r
  safe : Safe g m

/-- A `Safe` result is a finite claim only with the other two premises: the plain checker
accepts the graph and model, and the classifier admits the invocation. -/
theorem finite_claim {g : Graph} {m : String} {p : Check.St} (lim : Scope.Limits)
    (opts : List (String × String))
    (plainCheckerAccepts : Check.checkModel g m false = .ok p)
    (classifierAdmits : Scope.InScope lim g ⟨m, opts⟩)
    (semanticsSafe : Safe g m) :
    FiniteClaim lim g m opts :=
  { inCheckerDomain := ⟨p, plainCheckerAccepts⟩
    admitted := classifierAdmits
    unwitnessed := (Scope.scope_classify lim g ⟨m, opts⟩).1.mp classifierAdmits
    safe := semanticsSafe }

end SourceSem.Domain

#print axioms SourceSem.Domain.finite_claim
