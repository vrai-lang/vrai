# Experimental symbolic check of weak fair refinement

A model may already prove a property that forces a spec action to become disabled.
The experiment checks this implication for **every** weak fairness clause of every
requested spec, including all instances of a binder. It needs no list of reachable
states or all model starts. The writer still takes a first start to propose
an image shape. The kernel checks every start symbolically.

For example, suppose the model proves that every request eventually gets an answer.
A spec action can issue a reply only while the request is unanswered. On any fair
behavior and from any time, the action is either disabled already or disabled by
the time the answer arrives. This proves weak fairness. A strong fairness action
could be enabled and disabled alternately, so the checker refuses it.

## Statement

[RankedMap.Claim](RankedMap.lean) is a draft statement, separate from the
[ranking statement](../statement_v11/RankingStatementV11.lean). It keeps that
statement's model semantics. The only fairness helper is weak and runs on the
model table. The ranking proof checks agreement between raw and admitted
enabledness and an admitted fair extension of every finite prefix. The spec
actions run on the table of the source's expansion of each request.
The claim quantifies over all admitted behaviors fair for the model and
all traces following the map. It includes every raw start and every raw
successor from an admitted state, even one excluded by a constraint.

[RankedMapCert.lean](RankedMapCert.lean) combines the symbolic checks for
induction, rankings and maps. On the same invariant, a case tree must establish
that each spec action runs to completion. If any result differs from the input,
the model must satisfy the antecedent of the ranked property and falsify the
consequent. Stuttering results alone leave an action disabled. A fault, a gap,
an omitted request or an incomplete case split gives no proof.

[RankedMapLoad.lean](RankedMapLoad.lean) checks the placement of each request
against the graph. It proves that the fairness clauses are the same for every
model step table. The candidate carries no model starts. Only after the
symbolic start and step checks supply the actual model context does the proof
instantiate the clause reading. It then recovers exactly the finite reading
in the statement, with all the actual starts and steps.

## Running the experiment

Use `just build` with a build directory. To choose automatically, run
`just fair BUILD OUT SPOCK DUMP ENTRY MODEL` with a fresh output directory.
This opts into `--experimental-fair-refinement`. [FairRoute.lean](FairRoute.lean)
reads the effective settings, including inherited constraints and rankings.

* Without a constraint, it selects [Spock ranking replay](../v11_fair_rank/README.md).
* Under a constraint, it selects the symbolic proof here when the spec goals
  are all weak and the first readable leads-to ranking loads.
* For other readable constrained requests it selects
  [finite constrained replay](../v11_within_rank/README.md).

The choice is untrusted. The selected route has to load the source afresh,
verify its own obligations and pass its own audit. Failure leaves the request
open. The experiment produces no ledger entry.

To request the symbolic proof explicitly, use `just prove` with the build
directory, a fresh output directory, the path to `surface_ast_dump`, a
repository-relative source and a model name. The recipe opts into
`--experimental-ranked-map`. The source graph exported by the parser is trusted.
The automatic proposer gets only that graph and the model name. The first
readable property ranking in the source is used. The ordinary discovery,
writer, process and proof budgets still apply.

When discovery finds no invariant, the fallback uses the source's effective
constraints, invariants and inductive predicates. It splits compound predicates
with the existing clause generator. [DeclaredIntervals.lean](DeclaredIntervals.lean)
follows comparisons whose other branch immediately fails or returns false.
For example, if two balances sum to three and each is at most three, the sum
supplies a lower bound of zero on each balance. The writer proposes missing
upper or lower bounds this way, then tries the linear comparisons again.
A previously unsafe sum can now provide both directions of an equality.
The kernel checks the strengthened invariant
at every start and on every step. It never assumes the writer's deductions.

`just controls` takes the build directory, a fresh output directory and paths
to Spock and the exporter. It compares with the engine and checks both
requests, including an action whose only result after progress is a stutter.
A different map hides the completed step. Spock must report a fairness
violation and the kernel must reject reusing the positive evidence. A second
example alternates between two states. The unused spec action is enabled at
just one of them. Spock accepts the weak version and refutes the strong one.
The checker must prove the weak version and leave the strong version open.
Another model has two starts. Its first has a legal image and its second
does not. Spock and the writer must both reject it.
A transfer control exercises the fallback directly. It checks that both lower
bounds were found, rejects a transfer that loses a unit, and replays the good
certificate against two false intervals. One excludes a start and the other
excludes a successor.

The intended consumer is the source certification driver when a ranking proof
would leave a fair refinement pending. This recipe issues no receipt. It changes
neither the scope of a ranking receipt nor automatic totals. Other properties,
step properties, strong spec goals and cases requiring a different progress
argument remain outside this experiment.
