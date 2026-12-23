# The v1.1 source statement

Experimental and unsigned. `SourceStatementV11.lean` has the one statement
that a v1.1 result makes about a source. It needs its own human review before
anything relies on it. The signed v1.0 profile does not cover it, and no v1.0
receipt or policy accepts it.

`Claim graph model scope constraints pending outcome` says:

* The reader accepts model `model` of the decoded graph `graph`.
* `scope` is `Full`, or lists every setting that the outcome does not cover,
  such as fairness, properties, `rankings` or `expect`, an empty list too.
  `Full` means that nothing but the constraints was taken out of the model.
* `constraints` lists the occurrences of the state constraints in force.
* `pending` lists the refinement requests, which stay open.
* `outcome` is `safe`, or `violation` with a trace and a failure.

`terminal` and `deadlock = false` are neither omitted nor constraints. They are
part of the model that the outcome is about, like its invariants.

Parsing and type checking of the source text are not part of a claim.

| Theorem | Says |
|---|---|
| `claim_plain` | With no constraints, the outcome is `F0.V11.Safe` or `F0.V11.Violation` |
| `claim_constraints` | Two claims about one model have the same scope, constraints and requests, so no claim can drop or change one |
| `Claim.filters` | The constraints named are the ones the program applies |
| `claim_exclusive` | No model has both outcomes |
| `recover_full` | A claim that omits nothing leaves no request open and has the `Full` outcome |
| `claim` | Turns a proof about the program into a claim, once the kernel has checked its description |

`Setting`, `Scope` and `omitted` come from the v1.0 draft in
`../contract-design/SourceStatement.lean`, which is pinned and unchanged. The
rules for constraints are in `../v11/V11Constrain.lean`.

`just build` and `just prove` in `../v11` compile the statement and prove a
claim for every outcome in the ledger.
