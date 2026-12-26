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
* `constraints` lists the constraints in force in source order, each by its
  setting, `constraints` or `step_constraints`, and the position of that
  setting. State constraints judge a step before step constraints do, whichever
  setting the source writes first.
* `pending` lists the refinement requests, which stay open.
* `outcome` is `safe`, or `violation` with a trace and a failure.

`terminal` and `deadlock = false` are neither omitted nor constraints. They are
part of the model that the outcome is about, like its invariants.

A `test` item is not in `scope` either. It is a declaration of the source beside
its models, not a setting of one. It tells a driver how to run a model against
an implementation, and a claim says nothing about such a run, whatever the test
expects. `graph` still holds every `test` as it is written. Only the loader
passes over them.

`OmissionStatementV11.lean` goes around this statement and those below when a
model sets `expect = ok`, `deadlock` or `empty_init`. Its claim names the graph,
the model, the setting's name and position, the reason
(`testExpectation`) and the statement about the rest, whose `scope` lists the
setting. So it is never `Full`, and it says nothing about what a test run finds.
`p1_omission.json` lists its sources. The v1.0.1 validator is unchanged: v1.1
keeps the one entry from it.

Parsing and type checking of the source text are not part of a claim.

| Theorem | Says |
|---|---|
| `claim_plain` | With no constraints, the outcome is `F0.V11.Safe` or `F0.V11.Violation` |
| `claim_constraints` | Two claims about one model have the same scope, constraints and requests, so no claim can drop or change one |
| `claim_slots` | The constraints named are the ones the program applies, in the same order and of the same kind. `F0.V11.attached` adds that each runs the function its source entry names |
| `claim_exclusive` | No model has both outcomes |
| `recover_full` | A claim that omits nothing leaves no request open and has the `Full` outcome |
| `claim` | Turns a proof about the program into a claim, once the kernel has checked its description |

`Setting`, `Scope` and `omitted` come from the v1.0 draft in
`../contract-design/SourceStatement.lean`, which is pinned and unchanged. The
rules for constraints are in `../v11/V11Constrain.lean`.

## With step properties

`StepStatementV11.lean` is a second statement, which covers `step_properties` as
well. The first does not change, and lists the setting as an omission.
`Claim graph model scope constraints properties pending outcome` differs from it in
three places:

* `properties` is `some ⟨position, names⟩` with every method listed, in source
  order, or `none` if the model does not set `step_properties`. An empty list is
  `some ⟨position, []⟩`.
* `scope` never lists `step_properties`, so `Full` is possible with them.
* `outcome` may also be `stepViolation` with a trace and a `StepFailure`. The last
  step of the trace fails, and the constraints may exclude its last state.

| Theorem | Says |
|---|---|
| `claim_free` | Without the setting, this claim is the first one, with the same scope, constraints, requests and outcome |
| `claim_states` | A `safe` or `violation` claim here gives the first claim, whose scope has the setting too |
| `claim_fixed` | Two claims about one model have the same scope, constraints, properties and requests |
| `claim_steps` | The properties named are the ones the program judges, in the same order. `F0.V11.attachedS` adds that each runs the function its source entry names |
| `claim_exclusive` | A model with a `safe` claim has no other outcome |
| `accounted` | Everything the first statement omits is omitted here or is the setting named |
| `recover_full` | A claim that omits nothing leaves no request open |
| `claim` | Turns a proof about the program into a claim |

A model whose step fails can also have a state that fails, and then both violation
claims hold.

## With temporal properties

`TemporalStatementV11.lean` covers `properties` and `fairness`. It takes `RefineStatementV11` as it is and adds the list
`asked`, with every entry of `properties` and its standing, and two outcomes: `holds ks` names the entries that are proved,
and `refuted k l` names one entry and the fair behavior on which it fails.

| Theorem | Says |
|---|---|
| `properties_retained`, `fairness_retained` | `properties` is an omission as long as an entry is open, and `fairness` as long as an entry or a refinement is |
| `expect_retained`, `others_retained` | Every other setting stays as in `RefineStatementV11` |
| `claim_states`, `claim_below` | An outcome about states is the older claim, and `holds` gives the older safe claim |
| `open_refuted` | `refuted` leaves every other entry and every refinement open |
| `claim_exclusive` | No entry holds in one claim and fails in another |

[TASKS_TEMPORAL.md](../v11/TASKS_TEMPORAL.md) has the meaning of the formulas and of fairness.

## With fair refinements

`FairRefineStatementV11.lean` covers the requests of `refines` whose specs state a fairness, and binders in a fairness. It
takes `TemporalStatementV11` as it is and adds `fairs`: every request with what becomes of it, each clause for each choice of
values, and the clauses of the model. Its outcomes are the older ones, `holds ps ks` with the properties and the fair requests
that are proved, `refuted k i l` with a request, a clause of its spec and a fair behavior, and `violation` with the trace to a
start or a step of a fair request that is none of its spec.

| Theorem | Says |
|---|---|
| `claim_older`, `claim_below` | An older outcome is the older claim with the same scope, and `holds` gives the older claim with the fair requests open |
| `refines_retained` | `refines` is an omission exactly as long as a request is open |
| `claim_requests`, `claim_holds` | Every request of the source is listed once, in its order, and one that holds is judged by every clause of its spec |
| `claim_exclusive` | No request holds in one claim and fails in another |

[TASKS_FAIR_REFINE.md](../v11/TASKS_FAIR_REFINE.md) has the meaning of the binders and of a request.

## With properties of the past and deadlines

`PastStatementV11.lean` covers `always` of a formula of the past, and `within(k) { leads_to(p, q) }`. It takes
`TemporalStatementV11` as it is and adds `timed`: the properties that are judged here, each with `past` or with the bound of
the source. Its outcomes are the older ones, `holds ks ps` with the older and the new properties that are proved, and
`refuted k l` with a behavior that breaks one.

| Theorem | Says |
|---|---|
| `claim_older`, `claim_below` | An older outcome is the older claim with the same scope, and `holds` gives the older claim with the new properties open |
| `timed_unread` | Each property that is judged here is unsupported in the older list, so none has two meanings |
| `expect_retained` | `expect` is an omission of every claim |
| `claim_exclusive` | No property holds in one claim and fails in another |
| `recover_full` | A claim that omits nothing has decided every property and left no refinement open |

[`v11_past`](../v11_past/README.md) has the checker and the models. The CLI uses it, and `p1_past.json` is its list.
Every proof that ends in it lists the states of the model, so each result is finite.

## With properties of a model with constraints

`ConfinedStatementV11.lean` covers `properties` and `fairness` of a model with `constraints` or `step_constraints`, which
`TemporalStatementV11` leaves open. It takes that statement as it is and adds `bounds`: every entry of `properties` with the
parts that it splits into, or why it has none. Its outcomes are the older ones, `holds ks` with the properties that are proved,
`broken k tr` with a trace to a start, a state or a step that breaks one, and `refuted k l` with a fair behavior within the
constraints that does.

| Theorem | Says |
|---|---|
| `claim_older`, `claim_below` | An older outcome is the older claim with the same scope, and `holds` gives the older claim with the properties open |
| `claim_constrained` | A claim that decides a property names a constraint |
| `confined_unread` | Each property that is judged here is open in the older list, so none has two meanings |
| `properties_retained`, `fairness_retained`, `expect_retained` | What stays open stays an omission, and `expect` always does |
| `claim_exclusive`, `claim_exclusive_loop` | No property holds in one claim and fails in another |
| `recover_full` | A claim that omits nothing has decided every property and left no refinement open |

[`v11_confined`](../v11_confined/README.md) has the meaning, the checker and the models. The CLI uses it, and
`p1_confined.json` is its list. Each such result is finite.

## With properties of branching time

`BranchStatementV11.lean` covers `possibly`, `always_branch`, `inevitably`, `potentially_always` and `possibly_next` over formulas
about one state, one inside another too, the first three also within a bound, and Boolean combinations of all of those. It takes `PastStatementV11` as it is and adds `branched`, the places of the
properties that are judged here. Its outcomes are the older ones, `holds ks ps bs` with the properties of each kind that are
proved, and `refuted k e` with a start, a path or a run that shows the failure. Both new ones include that the model is safe.

| Theorem | Says |
|---|---|
| `claim_older`, `claim_below` | An older outcome is the older claim with the same scope, and each claim gives an older one with the new properties open |
| `branched_unread` | Each property that is judged here is unsupported in the older list and not in `timed`, so none has two meanings |
| `expect_retained` | `expect` is an omission of every claim |
| `claim_exclusive` | No property holds in one claim and fails in another |
| `recover_full` | A claim that omits nothing has decided every property and left no refinement open |

[`v11_branch`](../v11_branch/README.md) has the checker and the models. The CLI uses it, and `p1_branch.json` is its list.
Every proof that ends in it lists the states of the model, also of one where a property fails.

## With questions about chances

`ProbStatementV11.lean` covers `almost_surely`, `positively_all` and `positively_exists` over `eventually(P)` with a predicate `P` of one
state, for all positive weights. It takes `BranchStatementV11` as it is and adds `questioned`, the places of the properties that
are judged here: all of the model or none. Its outcomes are the older ones, `holds qs`, and `refuted k v` with the start where
the answer is no for all weights. Both new ones include that the model is safe.

| Theorem | Says |
|---|---|
| `claim_older`, `claim_below` | An older outcome is the older claim with the same scope, and each claim gives an older one with these properties open |
| `questioned_unread` | If one is judged here, each property of the model is, and all are unsupported in the older list |
| `expect_retained` | `expect` is an omission of every claim |
| `claim_exclusive` | No property holds in one claim and fails in another |
| `recover_full` | A claim that omits nothing has decided every property and left no refinement open |

[`v11_prob`](../v11_prob/README.md) has the meaning, the checker and the models. The CLI uses it, and `p1_prob.json` is its list.

## One claim for handlers, generic functions and refinements

`ComposeStatementV11.lean` is the claim about a source that has to be rewritten before it is read. `Claim graph model route
idle bindings scope constraints properties requests pending outcome` says that the source has a normal form without effects and
generic functions, that `RefineStatementV11` holds for that, and that everything the claim names is at its place in
the source. The CLI uses it for each such model, in place of the two forms of the next section. It names the generic functions
that nothing calls. The copies that were made are not in it: the audit computes them from the source.
[TASKS_COMPOSE.md](../v11/TASKS_COMPOSE.md) has the details.

## Handled models and copies of generic functions

`LanguageStatementV11.lean` is the one claim about a source that the language features of Wave 13 need. `Claim graph model
report` takes a report of one of five forms. `source`, `step` and `refine` are the three statements above, unchanged
(`claim_source`, `claim_step` and `claim_refine` hold by `Iff.rfl`). The other two are about a source that
the reader does not accept as it is written:

* `handled` lists each binding of an effect with its place. The graph has a normal form, computed by `V11Handle`, and the
  first statement holds for that, with every position translated back to the source.
* `generic` lists each copy of a generic function with its types, and the generic functions that nothing calls.

A model that binds effects has no claim of another form (`claim_form`), and a model without states has none at all
(`claim_no_assumptions`). `AssumeStatementV11.lean` has the claim about such a model. It mentions no state, no start and no
scope, and neither statement can be turned into the other.

## Files

`p1.json` lists every file under the statement with its digest: 8 of v1.1 and 29
that v1.0.1 already pins. The other 4 pinned inputs are listed too. `just p1` in
`../v11` compares the list with the sources and a build. It is unsigned and
inactive. `p1_step.json` is the same list for `StepStatementV11`: these files and
two more, the statement itself and `../v11/V11Step.lean`. `p1_temporal.json` is the one for `TemporalStatementV11`,
`p1_compose.json` for `ComposeStatementV11`, `p1_fair_refine.json` for `FairRefineStatementV11`, `p1_past.json` for `PastStatementV11`,
`p1_branch.json` for `BranchStatementV11`, `p1_prob.json` for `ProbStatementV11` and `p1_confined.json` for `ConfinedStatementV11`.

Neither statement imports a certificate, state tree or search. What checks those is
in `../v11/V11Replay.lean`, `../v11/V11ConstrainCert.lean` and
`../v11/V11StepCert.lean`, which nothing here may import. `just controls` in `../v11` tests that.

`just build` and `just prove` in `../v11` compile the statement and prove a
claim for every outcome in the ledger.
