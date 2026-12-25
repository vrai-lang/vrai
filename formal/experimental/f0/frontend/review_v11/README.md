# Unsigned v1.1 statement packet for #577

**Status: unsigned, inactive. This is `v1.1.0-rc1`, the candidate that Wave 10 leaves for a reviewer.**
Only a human signs. No script here can sign, activate or change a pin.

The packet collects what a reviewer has to read before `SourceStatementV11.Claim` can be called a
reviewed statement. It sits beside [`review/`](../review/README.md), the unsigned v1.0.1 packet, and
imports its helpers without changing it.

## What rc1 describes

rc1 is the statement of the integrated Wave 10 tree. Its import closure has 37 modules, the ones that
[p1.json](../statement_v11/p1.json) lists: 29 that v1.0.1 already pins and 8 new ones. None of them is
a certificate, a search or a hint, and the scripts refuse one that is. rc0 described the statement
before it admitted `step_constraints` and before the second linker, `V11Link`.

The statement can still change. Then this packet is regenerated under the next number, and nothing
that was said about rc1 carries over.

## What to read

Start at [SourceStatementV11.lean](../statement_v11/SourceStatementV11.lean). Its roots are `Claim`,
`claim`, `claim_plain`, `claim_constraints`, `claim_slots`, `claim_exclusive` and `recover_full`.

| Layer | Files | Rule |
| --- | --- | --- |
| P0 | The 33 inputs of v1.0.1 and the two signed B0 inventories | Never change |
| P1 | The whole import closure of `SourceStatementV11`, each module `reused-P0` or `new` | Pinned here |
| P2 | Certificates, searches, the CLI and the Rust engine | Not pinned. Each job audits its own root |

The packet pins P0 and P1 together. The claim imports the pinned v1.0.1 statement and reader, so
those files give it its meaning too. Four P0 inputs are not under the claim. They have the group `P0`.

Three questions have separate answers, because each hides what another shows:

* **Which modules does the statement import?** [statement.modules](statement.modules) and `modules` in
  [imports.json](imports.json). The list comes from the sources and must equal the compiled imports.
* **What does each root depend on?** `roots` in `imports.json` has the axioms, the number of constants
  and the modules that hold them. A theorem can use less than its module imports.
* **Are the public types the reviewed ones?** [statements.tsv](statements.tsv) prints the type of every
  root and public declaration with all arguments shown.

[profile.conf](profile.conf) names the roots, the public declarations, the proof side and the review
queue. [pins.json](pins.json) holds the digests.

## What a claim does not say

* No v1.0.1 or B0 approval transfers to v1.1.
* Parsing and type checking of the source text are outside the claim. It starts at the decoded graph.
* What a `Projected` scope omits, the constraints and the open refinements are part of the claim. A
  claim with constraints speaks of the states that they admit, and of the invariants on those they
  exclude. None of the omitted settings is established.
* The Rust engine skips a successor equal to its source before it reads the step constraints. The
  Lean meaning checks every edge, so a step constraint that faults on such a step gives no verdict in
  Lean.
* A source of one file may declare `test` items. The reader passes over them, and `scope` does not list
  them.

Decisions by Josh, 2026-12-23:

| | Decision |
| --- | --- |
| J1 | A model that only has assumptions gets no claim. `Outcome` does not change |
| J2 | The target of a step that `step_constraints` excludes is still checked against the invariants |
| J3 | The set budget in `V11Core` stays at 4,096. Replaced on 2026-12-25: no limit that the language does not have |
| J4 | Simple effects are not part of Wave 10 |

## Rebuild and attack it

`just packet OUT` compiles the closure into the fresh directory `OUT`, inspects it and compares it
with the checked-in copies. `OUT` then has the packet and its `SHA256SUMS`, which #520 can attach
later. If anything differs, the reason and `proposal.json` say what. A new candidate is copied here
by hand, after reading the difference. `just reproduce A B` builds twice and compares.

`just controls OUT DUMP` breaks the packet and requires a refusal by the check that is named:

* **Closure.** A P1 module that imports a certificate, a search, a hint module or anything of
  `v11_sym`, also if the list calls it new. A module that is not listed, not in the closure or in
  the wrong group.
* **Bytes.** One changed bit in each P0 and P1 file and in each inventory. A P0 pin that moves along
  with its file.
* **Status.** Signed or active. An empty review queue, in the profile, the pins or the compiled check.
  A headline that exists before the signature.
* **Declarations.** A fourth axiom. A changed public type. A tree, a certificate or a closure as a
  premise of a root.
* **Sources.** The kernel proves that there is no claim that drops an omission or a constraint, calls
  a state constraint a step constraint or the other way round, lists the two kinds in the wrong
  order, leaves out an open refinement, or is Full although something is omitted. Nor is there one
  for any of the seven corpus models that only have assumptions.

A model with both kinds of constraint is described in either source order. The kernel first proves the
right description, then refuses the other order, a changed kind and a dropped constraint.
