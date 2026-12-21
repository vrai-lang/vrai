import StatementAudit

/- Reviewed module policy for the vrai.b0-source/1 product claim. The
entries are the definitions a reader reviews as the meaning of
`Run.sourceReading`; the modules are the only places that meaning may come
from. Review a change to this list like a statement change.

The audit derived this list from the implementation and checks it is the
smallest it accepts (#491 requirements 1 to 3): it is a starting inventory
for review, not its own justification. `Run.verified`, the issuing gate, is
not stated here: its whole proof is held to the dependency and axiom checks
of formal/experimental/b0dep instead. -/
namespace F0029.StatementAudit.Allowlist
open Lean

def b0 : Allowlist where
  entries := [`F0029.B0.V1.Certifies, `SourceSem.Outcome.Agrees,
    `F0029.B0.V1.project, `F0029.B0.V1.sites, `F0029.B0.V1.summary,
    `CertifiedRun.continuationFree, `F0029.RustSearch.Packet.call]
  modules := [
    -- The B0 v1 statement, its packet projection and the claim's packet.
    `B0V1Statement, `B0V1Packet, `RustSearchPacket, `RustSearchInputs, `RustSearchRows,
    `RustSearchValidation, `CertifiedRun.Order, `CertifiedRun.Transport,
    -- The B0 source language: reading, origin, catalog and installed bounds.
    `B0Language, `B0Origin, `B0Catalog, `B0Source, `B0Expressions, `B0Bounds,
    -- Scope admission, the request inventory and the receipt.
    `ScopeSyntax, `ScopeIdentity, `ScopeClassify, `ScopeFirst, `ScopeInventory, `ScopeReceipt,
    -- The independent source semantics the verdict is stated in.
    `SemValue, `SemEval, `SemFrame, `SemObservation, `SemSystem, `SemCheck, `SemDomain,
    `SemEngine, `SemOutcome, `SemVerdict,
    -- The plain surface checker and its syntax.
    `Surface.Syntax, `Surface.Pure, `Surface.Effects, `Surface.Check.Base,
    `Surface.Check.Expr, `Surface.Check.Model,
    -- The IR program and values the packet carries.
    `SpockIR.Syntax, `SpockIR.Value]

end F0029.StatementAudit.Allowlist
