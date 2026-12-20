# Independent source semantics for the finite safety fragment (#531)

The observable behavior of a selected model, defined on the surface syntax alone. No module here imports a resolver, a checker, a translator, evidence or a target term. The recipe compiles the core modules (`SemObservation` through `SemCheck`) against a scratch path that holds only `Surface.Syntax` and the classifier's `ScopeIdentity`, so such an import cannot build, and it rejects any core import other than those two and the core modules themselves. `Surface.Json`, `ScopeSyntax` and `ScopeInventory` join the path only after the core, for the fixtures and the joint regression.

| Module | Contents |
|---|---|
| `SemObservation` | Gaps, verdicts, load stops and diagnosed failures. Source identities (request occurrences, slots, deadlock policy) come from the classifier's `ScopeIdentity` (#580), see [source identities](../../../docs/research/source-identities.md) |
| `SemValue` | Values and signed 64-bit checked arithmetic, rounding toward zero as the Rust engine does |
| `SemActionTypes` | Effect admission checks for concrete method bodies, including call arguments, action positions and local bindings |
| `SemFrame` | Reading the selected model's declarations and entries from the entry unit |
| `SemEval` | Pure expressions (`eval`) and action bodies (`run`), on explicit fuel |
| `SemSystem` | Load order, initialization, steps, predicate slots, diagnosis, `Safe`, `Violation` |
| `SemCheck` | Checks with soundness proofs that turn a closed state list or a trace into `Safe` or `Violation` |
| `SemVerdict` | Source verdicts (#581): `Diagnosis` explains each failure case by case, `Closure` and `closure_safe` for a finite certificate, `Replay` and `checkReplay` for a reported trace start first, `replay_violation` back to `Violation` |
| `SemEngine` | The engine's order of failures at a state (`engineDiagnose`), exactly when it agrees with `diagnose` (`orders_agree_iff`), and `checkReported`, which certifies a reported failure only when both orders name it. Imports no fixture or control module. Built by `experimental-semantics-domain` |
| `SemEngineControls` | Simultaneous failures, generated checks, duplicates and competing faults, each against the engine's report |
| `SemCorrupt` | Executable corruption controls for a consumer's own receipt: `mutants` derives corrupted receipts (listed in its header) and `refusals` lists any still accepted. Imports `SemOutcome` and no fixture or control module. Built by `experimental-semantics-domain` |
| `SemCorruptControls` | `refusals` is empty on the lost update, duplicate-invariant and generated-check receipts (39, 36 and 32 mutants); a second interleaving is not detected |
| `SemEffectControls` | Effects pilot: the effect fragment on `fixtures/write_read.spock` and the counter fixtures, agreeing with Rust, with the init-swap and keyed-isolation controls, and the handle-discipline refusals |
| `SemAdmission` | Generated: on each fixture and corpus effect model, `load` refuses exactly when Rust rejects, with the listed exceptions |
| `SemEffectLink` | Effects pilot: `write_read` as a Composed `EModel`, agreeing with the source closure, and handler substitution from `Mem` to `Tail` |
| `SemFixtures`, `SemAdmissionFixtures`, `SemAdmissionFixtures2`, `SemAdmissionFixtures3`, `SemAdmissionFixtures4` | `fixtures.py` generates fixture graphs and splits the handle-discipline probes and variants across four modules to keep each build output under its size limit. |
| `SemControls` | Discriminating controls on quoted fixture graphs |
| `SemVerdictControls` | The lost update as the first verdict instances, and the controls that must reject |
| `SemDomain` | The domain: a `Safe` result composed with the plain checker's acceptance and the classifier's admission into the joint finite claim (`finite_claim`). Imports no fixture or control module. Built by `experimental-semantics-domain` after the classifier's joint recipe, outside the core |
| `SemOutcome` | Closure and replay for a receipt bound by the classifier (`Scope.Bound`, #581), tied to the premises of `finite_claim`. Imports no fixture or control module, so consumers of the API do not either. Built by `experimental-semantics-domain` |
| `SemOutcomeLostUpdate` | The lost update instances of `SemOutcome`, on the classifier's engine-linked bindings |
| `SemJoint` | Joint regression: the semantics and the classifier's inventory agree on occurrences and physical slots |

Run `PYTHON=python3.12 just experimental-semantics RUNNER OUT` (any Python 3.10 or later) with the lane runner and an empty or absent scratch directory; the recipe refuses a used one. `firewall.py` reads every `import` of the core modules, indented, modified or quoted, and runs its own controls first (`--self-test`). `just experimental-semantics-fixtures DUMP` regenerates `SemFixtures.lean` from `fixtures/*.spock` and `specs/lost_update.spock`.

Exhausted fuel, an unread construct or entry, and an ill-formed name are a `Gap`, never a fault. A step observes the candidates of `next` in order with duplicates, plus a fault flag. The fragment's successors (section 2.2, ordered and deduplicated) are `successors`, derived by keeping the first occurrence of each candidate, and the flag is the step fault. Reachability, `Safe` and `Violation` use `successors`; the raw list keeps order, multiplicity and a fault beside a success observable.

Read in this slice: Booleans, integer literals in signed 64 bits, names (locals, constants, variant constructors, atom labels), `Self`/state records with spread, field reads, literal sets, set union (left operand first, deduplicated), sequences and indexing, table construction over a domain, lookup, `update` and `.len()`, connectives with `==>`, equality, comparisons, checked arithmetic, conditionals, `let`, `all` and `exists` over atom domains, literal sets, literal ranges and literal range aliases (`type R = 1..3;`), `require`, `any` with arms or blocks, helper actions on `self`, pure helper methods and closed top-level functions, declared types meeting values (below), variant constructors with positional payloads, and generated bounds on range and range-alias fields, variant payloads and table, set and sequence elements. Range bounds are evaluated at load after the constants (alias targets, then variant payloads, then state fields); an overflowing endpoint, negation or exclusive predecessor stops loading with `boundFault`. Whether a construct is read is decided by `support`, a whitelist over the source and static types, before any operand runs: `support_first` proves an unsupported construct is a gap whatever its operands do, and `support_covers` proves, by cases over every expression constructor, that `support` admits only constructors on `handled`, a list kept beside `eval`'s arms by hand. A method on `self` is a state helper; on anything else it is `len` on a static `Map`, `Set` or `Seq`, or `update` on a static `Map`. A `-` is integer subtraction only when an operand is statically an integer; otherwise it is the set difference gap. A static type that is not known is a gap where it decides support or a `Nat` boundary.

Not read yet, each a gap: set intersection and difference, `xor` and shifts (with the fixed-width integers they apply to, `bit_operators_gap`), sequence `update` and other built-in methods, named variant payloads, a domain over a variant with payloads, range endpoints that are not literals (also in aliases), aliases to other types, tuple types other than pairs, the generic helper (F10), records other than the state struct and bound handler structs, a state record literal that writes a field twice, names an undeclared field or omits one without a spread (anywhere in the file, reached or not, as the Rust checker rejects the file), field types other than scalars, ranges, tables, sets and sequences, bare `Nat` constants, parameters, results and `let` annotations, a declared type this slice does not read (wherever a value meets it), constant values written on the declaration, model entries other than domains, bindings and the five keys, and every construct outside the fragment.

## Domain

Verdicts are claimed only for graphs and models the plain, non-recording checker accepts (`Check.checkModel g m false = .ok _`) and the scope classifier admits (`Scope.InScope`). `Safe`, `Violation` and every gap are defined on any graph, but outside that domain they mean nothing: a `Safe` result on a graph the checker rejects or the classifier refuses certifies no program. `finite_claim` in `SemDomain` states the claim with the domain as named hypotheses, `plainCheckerAccepts`, `classifierAdmits` and `semanticsSafe`, and concludes the joint `FiniteClaim`, including that no source witness puts the invocation out of scope. Run it with `just experimental-semantics-domain RUNNER OUT` on a scratch path where the classifier's `experimental-scope` and `experimental-scope-joint` recipes have run; the core recipe and its firewall do not change.

## Source verdicts

Two statements cover a finite safety outcome (#581). Both are checked against this semantics alone.

- **Closure.** `checkSafe g m S` accepts a state list `S` when it holds every start, every successor of a member is a member, and every member diagnoses clean. `closure_safe` turns that into `Safe g m`. `closure_mandatory` lists the mandatory checks as `Checks` at every reachable state:
  - `stepClean`: the step does not fault, and the state is not an enabled deadlock;
  - `typeChecks`: the generated range checks hold, or the state type states no bound;
  - `invariants`: every invariant request occurrence evaluates to `true`.
- **Replay.** `checkReplay g m tr f` takes the trace start first, as the engine reports it. It accepts when the first state is a start, each state is clean and steps legally to the next, and the last state's first failure is `f`. `checkReplay_sound` gives `Replay g m tr f`. `replay_violation` gives the #531 `Violation` of the reversed trace, and `replay_explained` gives the `Diagnosis` case of the failure. A step fault, the lowest faulting slot, the lowest false slot and an enabled deadlock are separate constructors, in that priority. `namesSlot` names the failing slot by its shared identity, which separates the generated range check (`.generated`) from an invariant request (`.request i`).

The trace order is chronological. `checkReplay` and `Replay` take states start first, as the engine reports them, and nothing else reverses them. `replay_violation` reverses once, into the final-first `Violation`.

Occurrences keep two spans apart: a request's written span, which `Scope.OccId` carries, and its declaration's span. `dup_requests.spock` requests the same invariant twice. `twice_occurrences` shows one declaration span and two written spans, each different from the declaration's. The first false slot wins, so the replay names request 0 (`twice_first`), and naming request 1 is rejected (`twice_not_second`).

`range_trace.spock` is a generated-check failure. Its counter steps from 2 to 4, past the declared `0..=3`, which the engine reports as `State.x: 0..=3`. The replay names slot 0 as `.generated`, while the invariant in slot 1 still holds.

Replay checks a trace against the source semantics. It does not pin which trace the engine reported: the other `two_procs` interleaving, where `b` reads first, replays too (`other_interleaving`). Binding the replay to the engine's actual trace is #585 B3.

A replay settles one slot at one state. Every other request is neither proved nor refuted by it, and stays open.

`SemOutcome` states both for a receipt whose binding is the one the classifier admitted (`Scope.Bound` from `ScopeReceipt`). The binding's physical slots and deadlock policy come from the classifier's inventory, and the semantics computes its own from the frame. Nothing proves for every graph that the two agree. So `agrees g m b` decides it for each receipt (`ctx.frame.slots = .ok b.slots` and the same deadlock enablement), and `evidence g m b` requires it next to the closure or replay check. Under `Agrees`, `agrees_names` shows the slot a failure names in the semantics is the binding's slot at the same index, and an enabled deadlock in the semantics is enabled in the binding.

- `source_closure` concludes a `FiniteClaim` and `Agrees`.
- `source_replay` concludes a `FiniteViolation`, `Agrees`, and the source failure the binding reads. A `FiniteViolation` carries the same domain premises as a `FiniteClaim`.
- `receipt_sound` does the same for a receipt that `Scope.Receipt.accepts` with `evidence` as the semantics' check.

`toPhysical` and `ofPhysical` show that the receipt's `Physical` failure mirrors `Failure` exactly.

`just experimental-semantics-audit RUNNER OUT` runs after the domain recipe. It prints the exact statement and axioms of every theorem in `SemVerdict`, `SemVerdictControls` and `SemOutcome`, and the definitions they are written in. The theorem list comes from `audit.py`, which reads it from the modules. The recipe fails if any theorem is missing from the output or uses an axiom outside the standard three.

The first instances are the lost update, matching the bridge tests of #585.

- `one_proc`: three explicit states close. Removing any one of them is rejected, and so is presenting them for `two_procs`.
- `two_procs`: the engine's five-state trace replays to `State::no_lost_update`, which is invariant occurrence 0 in slot 0.

The controls reject the following, each changing one thing:
- a dropped state;
- swapped steps;
- a trace stopped before the failure;
- a substituted failure kind or slot;
- a wrong slot identity;
- the other model;
- a later occurrence of a duplicated request;
- a trace whose prefix is not clean;
- an invariant slot named where the generated check fails;
- a changed write guard (`fixtures/lost_update_guard.spock`). It reaches the same 12 states the engine reports for the original run, so a state count does not tell the two apart.

Remaining trusted steps:
- In `one_proc_claim` and `two_procs_claim`, the plain checker's acceptance is a hypothesis, evaluated by `#guard` on the same graph term. `Bound` for the engine-linked bindings, `Agrees`, and the source reading are kernel decisions.

## Effects (pilot)

The model's `type I = H;` binds an `effect` interface `I` to a handler struct `H` that implements it, as the Rust lowering resolves it. An instance is a value of `H`. A field typed `any I` holds one, and a table can hold one per key. `I::new()` and an operation on an instance run `H`'s implementation, with `H` as the record type of `Self` (`handlerCtx`). An operation's result pair is a record with an empty type name, which no source struct can have. `let (a, b) = e` binds both names. `++` on sequences is read. A handler's bounded fields make slot 0 exist, and are checked through the instance. Only deterministic operation bodies are read; a `require` or choice inside one is a gap. Load admits a model that binds an effect only if every method body is in an explicit allowlist of instance shapes (`blockHandles` in `SemFrame`), and refuses everything else with a frame gap:
- an operation on `self.F`, `self.F[k]` (`k` a parameter no `let` has rebound) or a live local, consuming it once;
- `I::new()` outside the methods reachable from `next`;
- a move `let y = x`;
- pure statements;
- a tail record (base `..self` or none) whose instance fields get only live instances, placing each exactly once, at its origin or (if fresh) in an instance field or a whole table, and whose other fields are pure;
- or a tail of `self`, action calls and `any` with no live instance.

Rebinding an instance name or key, a name bound twice by one pattern, `self` as a value, record literals outside the tail, a parameter typed by the state, a handler or an interface, a state field holding instances in any shape but `any I` or `Map<K, any I>`, and any instance use in a function are refused. `any` and refutable `let`s are never pure. Three Rust rules are mirrored: after an operation, a `require` and `one_of` are refused (`commit_refusals`); an operation's result is bound as `h` or `(h, r)` as the interface declares its result; and the Rust checker's interface and implementation checks (`declCheck`, `conformance`, `definedTwice`; `conformance_refusals`, `trait_refusals`; the design note has the table). The allowlist is not proved to imply Rust's discipline, and some shapes Rust admits are refused (the design note lists them). `SemAdmission`, generated by `rust_controls.py`, states that on the fixtures and the corpus effect models, and only there, `load` refuses exactly when Rust rejects; for a model that binds an effect, `load` is ready when Rust admits and otherwise refuses by the handle discipline or the record-literal check. The generated file lists each intentional exception with its reason: an operation in an `if` branch, a rebound key parameter, a state parameter in an unused function, a key bound or rebound by a `let`, `one_of` over a literal after an operation, fixed-width integers, computed range bounds, and other records.

The generated check reads a table whose key type is a range at every key and every value, as Rust's `Plan::Map` and its slot-per-key overflow check do: `bounded_keys` checks a safe model and a failing key at the initial state, after a step, in a table checked whole (100 keys), beside a false invariant, and a failing value, each on Rust's trace. `keyed_log_counts` checks that exploring the `keyed_log` models finds as many states as Rust's exploration counts (103 and 83). It counts the explored lists and does not prove them closed. The 625-state `two_counters` exploration is not counted: its `decide +kernel` exceeded 16 GiB.

The Rust half of the controls is `just experimental-semantics-rust SPOCK`. It runs `spock check` on every fixture and the corpus effect models, compares each model's outcome and spock's exit code with `fixtures/rust_outcomes.json`, and checks that `SemAdmission.lean` is what Rust's outcomes give.

`SemEffectLink` (recipe `experimental-semantics-effects`, which also builds the Composed modules it imports) connects `fixtures/write_read.spock` to the Composed handler-substitution theorem. The model is written by hand as a Composed `EModel` with one `Log` instance per key. `mem_agrees` checks, on every state of the source closure of `mem`, that the source successors are exactly the encoded steps of the model bound to `Mem` (by `Act.eval`, complete by `eval_exact`), from the encoded initial world; `tail_zero_agree` checks `Tail` and `Zero` the same way. `step_frame`: a step at one key leaves every other key's instance unchanged, under any handler (`keyed_frame_prog`). `tail_source_safe` brings the substituted guarantee back to the source: `Safe writeRead "tail"`, from `tail_reads_back` and correspondence checks over a box of worlds fixed by bounds alone (it contains states where the property fails), with no check of the property over the source closure. `mem_reads_back` proves the property of every behaviour of `M[Mem]`, with the decoded closure as the invariant. `tail_reads_back` carries that proof to `M[Tail]` by `obs_subst_safety` and `tail_sim`, with no new protocol proof. `zero_no_sim`: `Zero` breaks the property on a reachable behaviour, so no relation makes it simulate `Mem`.

## Which failure is named

The fragment leaves open which failure is reported first when a state has several, and `diagnose` differs from the Rust engine here. `diagnose` names a step fault, then the lowest faulting slot, then the lowest false slot, then a deadlock. The engine checks a state's type (slot 0), then its invariants in list order, reporting the first that is false or faults, before it computes the state's successors, where it reports a step fault and then a deadlock. `SemEngine` states that order as `engineDiagnose`, over the same slots and step, and leaves `diagnose` as it is.

Whether some failure exists does not depend on the order (`engine_none_iff`), so neither do `Safe` and the existence of a `Violation`. Where nothing is a gap, the two orders name the same failure exactly when `ordersAgree` holds (`orders_agree_iff`): no slot fails, or the step does not fault and the first failing slot faults or no slot faults. At one state they differ in two shapes only: a failing slot beside a faulting step, where the engine names the slot, and a false slot before a faulting one, where the engine names the false slot.

Since the receipt certifies the engine's answer, `checkReported` accepts a failure only when the trace replays to it under `diagnose` and `engineDiagnose` names it at the last state. It is exactly a checked replay and the checked condition `agreeAt` at the last state (`checkReported_iff`), and a replay with `agreeAt` gives the engine's report (`replay_engine`). Where the orders disagree, no failure is certified for the trace (`reported_agree`), and `evidence` in `SemOutcome` withholds the receipt. `receipt_sound` keeps its statement; `receipt_reported` and `source_reported` add `EngineNames`.

`engineDiagnose` is a model of the engine's order at the reported last state, checked only against the probes below. That it matches the engine there on every graph is a trusted step. The characterization is per state: across states the engine checks a successor's slots before a later action of the parent runs, so it can report a failure on a successor of a state whose step faults. That trace does not replay, since its parent is not clean, so the report is withheld: sound, but not complete.

The controls in `SemEngineControls` run on `fixtures/orders.spock` and `fixtures/orders_range.spock`. `failuresAt` checks which failures are present at the last state. Each control records the failure `spock check --json` reported.

| Control | Failures at the last state | Engine | `diagnose` | Certified |
| --- | --- | --- | --- | --- |
| `two_false` | two false invariants | first | first | yes, the second is not |
| `two_faults` | two faulting invariants | first | first | yes, the second is not |
| `fault_then_false` | faulting invariant, then a false one | the fault | the fault | yes |
| `deadlock_and_false` | false invariant, deadlock | invariant | invariant | yes, the deadlock is not |
| `deadlock_and_step_fault` | faulting step, no other successor | step fault | step fault | yes, the deadlock is not |
| `step_fault`, `deadlock_only` | one failure | it | it | yes |
| `duplicates` | the same invariant listed twice | occurrence 0 | occurrence 0 | yes, occurrence 1 is not |
| `lost_update` | `State::no_lost_update` | it | it | yes |
| `false_then_fault` | false invariant, then a faulting one | the false one | the fault | no |
| `step_fault_and_false` | false invariant, faulting step | invariant | step fault | no |
| `step_fault_and_fault` | faulting invariant, faulting step | invariant | step fault | no |
| `range_and_fault` | generated range check false, faulting invariant | slot 0 | the fault | no |
| `successor_first` | false invariant on a successor of a state whose step faults | invariant at [0, 1] | step fault at [0] | no |

## The trust boundary for a reported failure

For one engine-linked failure, the semantics establishes the following from the receipt alone.

* The rows replay from a start to the reported failure, each prefix state clean, and both orders of failure name it at the last state (`checkReported`, through `evidence`).
* The physical slot reads, under the classifier's admitted binding, as the claimed source failure: the written occurrence, by index, with its name and span, or the generated checks (`Receipt.accepts`, `Bound`).
* Every corruption in `SemCorrupt.mutants` is refused on the controls. Rows: each dropped, repeated or adjacent pair swapped, every proper prefix including the empty trace, and the reversal. Failure: every other kind and slot. Source reading: every other occurrence of a repeated name, the generated checks, a corrupted name or span. Binding: the claimed occurrence or generated checks renamed or shifted, an occurrence dropped or repeated, requests or slots reordered, the generated offset shifted by one, and the model, options, mode, assumptions or deadlock policy changed. A consumer runs `refusals` on the receipt built from its own capture and requires the empty list.

What it does not establish, and the consumer's custody must:

* **The rows are the engine's.** A second valid interleaving to the same failure, of the same length, is accepted with the same failure, source reading and length (`interleaving_not_detected`). Only #585 B3, which binds the staged rows to the retained engine observation, rules it out. Returning counts or a digest from the checker does not.
* **The failure is the engine's.** The checker takes the reported name and derives the slot by evaluation. That `engineDiagnose` matches the engine at the reported last state is the trusted step above, checked by probes only.
* **Cross-state reports.** Where the engine reports a successor's failure before a later action of the parent faults, the trace does not replay and certification is refused (`successor_first`).

Parsing, export and quotation of the graph, the classifier's inventory, and plain checker acceptance (a hypothesis evaluated by `#guard`) remain trusted as listed above.

## Declared types meeting values

One function, `checkValue`, checks a value against a type. In `nat` mode it reads the `Nat` leaves, as the Rust lowering's `ToNat` boundary does, and a negative one faults. In `range` mode it reads the range leaves, as the engine's type check (`Plan`) does, and one outside its bounds fails. Each place a declared type meets a value uses the mode the Rust engine applies there, checked against the engine on the fixtures named:

| Where | `Nat` positions | Range positions | Controls |
|---|---|---|---|
| Constants | while constants are evaluated; loading stops at the binding | after every constant is evaluated and the range bounds are computed, in evaluation order; loading stops at the binding | `constants_checked`, `plan_positions` |
| State fields, at init and every step | when the record is assembled; a fault | the generated slot 0 | `nat_store`, `nat_positions_checked`, `payload_violation` |
| Constructor payloads | at construction; a fault | through the state field that holds them, slot 0 | `payload_slot` |
| Parameters | a fault | not checked | `nat_positions_checked`, `ranges_unchecked` |
| `let` annotations | a fault | not checked | `nat_positions_checked`, `ranges_unchecked` |
| Helper results | a fault | not checked | `nat_positions_checked`, `ranges_unchecked` |
| An `update` value | against the receiver's static value type, where a valued `if` has its first branch's type (`tyOf`); a fault | not checked | `nat_table_update`, `nat_first_branch`, `int_first_branch` |

`checkValue` has one case per type constructor and recurses into every component the engine's `Plan` recurses into. A value whose shape does not fit its type is a gap, never accepted (`checkValue_fits`, by cases over every type and value constructor):

| Rust | `checkValue` case |
|---|---|
| `Plan::Range(lo, hi)` | `.range a b` against `.int`; `.nat` against `.int` in `nat` mode |
| `Plan::Def`, `DefPlan::Struct` | `.state` against `.record`, field by field (the state struct only; other records are a gap) |
| `Plan::Def`, `DefPlan::Variant` | `.variant t` against `.ctor`, payload by payload, the payload types read from the frame |
| `Plan::Fields` (tuples) | none: a tuple type is a gap at `ofType` |
| `Plan::Elements` | `.set t` against `.set`, `.seq t` against `.seq`, element by element |
| `Plan::Map(keys, values)` | `.map k v` against `.map`, every key, then every value |
| no plan: `Bool`, `Int`, atoms | `.bool`, `.int`, `.atoms d`: the shape only |

