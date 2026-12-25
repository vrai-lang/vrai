# Parametric stock ledger (#557)

The [parametric-stock recipe](../justfile) takes the same fresh output directory,
lane guard, Lean binary and AST dumper as `stock-ledger`. It builds the concrete
proofs first. The seven additional modules consume that same source export.
There is no stock loop, state search or generation of instance proofs.

## Family and proof boundary

`Stock.Family.family n b` rebinds the two literals in the exported
`conserved` model to stock `n` and return flag `b`. The original file
declares fixed values. `concrete` proves equality to the unchanged export
at `2, true`. Source spans refer to the template. The false branch binds
the flag directly in `conserved`. The [separate concrete proof](../stock/LostUnit.lean)
checks the inherited `lost_unit` model. Its trace agrees at stock 2.

`binding` proves the existing loader on the operational graph evaluates the
constants, passes the assumption and starts at (n, 0). The metadata reader,
source actions, predicate slots and strengthening are checked against the
symbolic program. The operational graph removes the validated annotation
under the [isolated reader](../stock/README.md). Issuance remains unchanged.

## Universal results

* `conservation` proves `ViewSafe` for every integer from 0 through
  9,223,372,036,854,775,807 with credit enabled. Every reachable row has
  nonnegative, representable fields summing to n and held at most n.
  A positive source balance leaves room for the destination increment
  even at maximum stock. The eight ledger obligations use symbolic arithmetic.
* `lost_credit` proves a checked violation for every positive stock in that
  range with credit disabled. Reserve then cancel gives (n, 0), (n−1, 1),
  (n−1, 0). The replay proves a clean prefix and a first failure at slot 0.
  `steps` covers the deficient final row too, ruling out a masking step fault.

`StockEndpoints` applies the proofs at each endpoint. Negative stock fails
the assumption. A literal above the maximum is a load gap. Stock zero is
safe even without credit, and restoring credit rejects the loss trace at
every supported stock. `StockFamilyAudit` checks all 20 public theorem roots.
