# Experimental symbolic check of weak fair refinement

A model may already prove a property that forces a spec action to become disabled.
The experiment checks this implication for **every** weak fairness clause of every
requested spec, including all instances of a binder. It needs no list of reachable
states. The writer and the quotation of each map read just the requests and
fairness clauses. The full reading still binds the real model starts. Use the
check only on a source whose starts fit that reader.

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

## Running the experiment

Use `just build` with a build directory. Then use `just prove` with that
directory, a fresh output directory, the path to `surface_ast_dump`, a
repository-relative source and a model name. The recipe opts into
`--experimental-ranked-map`. The source graph exported by the parser is trusted.
The automatic proposer gets only that graph and the model name. The first
readable property ranking in the source is used. The ordinary discovery,
writer, process and proof budgets still apply.

When discovery finds no invariant, the fallback uses the source's effective
constraints, invariants and inductive predicates. It splits compound predicates
with the existing clause generator. [`declaredIntervals`](../v11_sym/SymHint.lean)
follows comparisons whose other branch immediately fails or returns false.
For example, if two balances sum to three and each is at most three, the sum
supplies a lower bound of zero on each balance. The writer proposes missing
upper or lower bounds this way. The kernel checks the strengthened invariant
at every start and on every step. It never assumes the writer's deductions.

`just controls` takes the build directory, a fresh output directory and paths
to Spock and the exporter. It compares with the engine and checks both
requests, including an action whose only result after progress is a stutter.
One initializer has a legal first image and an illegal second one. Another
faults in its second branch. The maps must load independently and the
checker must reject both models.
A different map hides the completed step. Spock must report a fairness
violation and the kernel must reject reusing the positive evidence. A second
example alternates between two states. The unused spec action is enabled at
just one of them. Spock accepts the weak version and refutes the strong one.
The checker must prove the weak version and leave the strong version open.
A transfer control exercises the fallback directly. It checks that both lower
bounds were found, rejects a transfer that loses a unit, and replays the good
certificate against two false intervals. One excludes a start and the other
excludes a successor.

The intended consumer is the source certification driver when a ranking proof
would leave a fair refinement pending. This recipe issues no receipt. It changes
neither the scope of a ranking receipt nor automatic totals. Other properties,
step properties, strong spec goals and cases requiring a different progress
argument remain outside this experiment.
