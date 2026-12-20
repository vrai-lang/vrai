# Effects through F0029: pilot design

Pilot for carrying effect models through F0029 evidence, toward
[#521](https://github.com/vrai-lang/vrai/issues/521). The cohort is four effect selections
from the [#586](https://github.com/vrai-lang/vrai/issues/586) inventory, all outside the
current finite graduation fragment: `two_counters.m`, `init_order.m`, and `keyed_log.mem` and
`keyed_log.tail` (all in `spock/examples/effects`). The graduation cohort and its acceptance
are unchanged.

## What exists

| Piece | Where | What it gives the pilot |
| --- | --- | --- |
| Effect signatures, handlers, contracts | `formal/Composed/Composed/Effects.lean` | `Handler`, `Refines`, `runL_sim`: a handler is an `Act` program per operation |
| Per-key instances | `formal/Composed/Composed/EffectKeyed.lean` | `Lens.key`, `Handler.keyed`, `keyed_frame`, `hsim_keyed`, `keyed_driver_accepted` |
| Handler substitution | `formal/Composed/Composed/EffectSubst.lean` | `EModel`, `behaviour_subst`, `obs_subst_safety`, `errFree_subst` under a simulation `R` |
| Hand port of a Spock effect model | `formal/Composed/Composed/Examples/TokenRing.lean` | Mutual exclusion proved once against the network contract, for three handlers. Not generated from or checked against the source |
| Handle discipline (opacity, linearity) | `formal/Discipline`, `formal/Pipeline/Pipeline/Surface/Handles.lean` | One live handle per state. `elabFx` refuses two interface fields and `Map<K, I>` |
| Interface resolution | `formal/Surface/Surface/Effects.lean`, `Check/Model.lean:1390-1413` | The checker replaces each bound interface by its handler, as Rust's `lower.rs` does; `St.effects` records the bindings when recording |

## What Rust reports

Rust resolves `type Counter = Cell` by substitution before checking, so a handle is the
handler's value and a state is the substituted record (`left: Cell { n }`). The reports have
no instance identity beyond field names in trace lines (`left.add`).

| Selection | Outcome | Distinct | Generated |
| --- | --- | --- | --- |
| `two_counters.m` | ok | 625 | 3751 |
| `init_order.m` | ok | 625 | 3751 |
| `keyed_log.mem` | ok | 103 | 299 |
| `keyed_log.tail` | ok | 83 | 259 |

None of the four selects a request, so each claim is "no fault, every generated check holds".

## Where F0029 stands

F0029's assembly requires `st.effects = []` (`InstanceAssembly.lean`), and the independent
semantics has a gap at an `effect` declaration (`load` gives `gap frame declaration` on all
four). So today an effect model reaches neither side. The checker's plain path already
resolves interfaces, so F0029's typed model of an effect selection would be the substituted
plain model, with the effect structure erased.

## What the evidence must carry

1. **Binding.** Each interface, its handler, and the model setting that binds them, by span.
   It must be checked against the checker's `St.effects` and the source.
2. **Instance inventory.** Every instance position in the state type, as a path: a field
   (`left`, `right`) or a keyed family (`cells[k]` for `k : Node`), with its interface.
   `two_counters` has two fields and one keyed family. `keyed_log` has one keyed family.
3. **Operation sites.** For each action, each operation, by receiver path, operation and the
   path its returned instance goes back to. Handle confusion is a site whose result goes back
   to another path. Linearity is what makes the substituted reading the effect reading, so
   the sites must satisfy the discipline, extended from one live handle to one per path.
4. **Rows.** Unchanged: substituted values, as Rust reports them. A state's projection to
   (protocol fields, instance map) is what handler substitution reasons about. It is computed
   from the inventory, not supplied.
5. **Substitution.** For a second handler, a simulation `R` between the two handler states
   and its check on each operation. `R` must hold at `new` (`NewSim` in TokenRing). With it,
   `obs_subst_safety` and `keyed_driver_accepted` carry safety of the protocol fields.

## Smallest end-to-end target

The four corpus models stay unchanged, so they stay comparable with the #586 inventory.
Every invariant below is in a new pilot fixture under
`formal/experimental/semantics/fixtures`, and each fixture is first probed with
`spock check --json`.

Both counter models disable deadlock and select no request. Their checks establish only fault
freedom and the generated type checks, so a closure on them is a weak claim.

**First priority: the source-to-Composed link.** The question is whether source operations
connect to the Composed machinery, so that `obs_subst_safety` (`EffectSubst.lean`) carries a
protocol property, proved once, across a verified handler substitution.

1. **Effect fragment of the independent semantics.** Add it to
   `formal/experimental/semantics`, written from the source rule rather than by reusing
   `Surface.Effects`:
   - read `effect` declarations and the model's `type I = H`;
   - dispatch `I::new()` and an operation on an `any I` value to `H`'s implementation;
   - keep instances as handler values.
   Deterministic handler operations only; anything else is a gap.
2. **Write-then-read fixture.** A keyed log where an action writes `v` at key `k`, then reads
   key `k`. The property is that the value returned equals the value just written.
   - `Mem` and `Tail` both satisfy it.
   - A handler whose `last` always returns 0 must violate it on a reachable execution,
     confirmed by Rust and by a source replay.
3. **The link.**
   - Write the fixture's protocol as a Composed `EModel` over the keyed `Log` effect, with
     `Mem`, `Tail` and the zero handler as Composed `Handler`s.
   - Show, by `Act.eval` (`EvalFuel.lean`, `Finite.lean`), that on every source state the
     source successors decode to exactly the outcomes of `EModel.step` under that handler.
   - Prove `HSim` from `Tail` to `Mem`, and apply `obs_subst_safety` to carry the protocol
     property from `M[Mem]` to `M[Tail]`.
   - The zero handler has no such simulation, and its violation shows the property is not
     vacuous.
4. **Keyed log observations.** A second fixture adds the invariant "every observed value lies
   in `0..=round`". Both handlers satisfy it. So does the zero handler, since all-zero
   observations are reachable at every round, so this invariant alone says nothing about
   substitution. It is a control on that point, not evidence.

**Second priority: counters.**

- **Frame.** An operation on one instance leaves every other instance unchanged. This is
  stated on the source semantics and linked to `keyed_frame` (`EffectKeyed.lean`) for the
  keyed family.
- **Init-order control.** `init_order.spock` calls `a.add(0)` and every instance starts at
  zero, so a swap there is unobservable. The control fixture uses `add(1)` and initial values
  that tell the instances apart. A swapped initialization must then change the start states.
- **Handle confusion.** `bump_left` stores its result in `right`, or `bump_cell` updates key
  `k + 1`. A planted frame invariant in the fixture must fail on a source replay and in Rust.
- **Closure.** The 625-state closure of `two_counters.m`, if the kernel cost allows it. If it
  does not, a smaller fixture with the same structure.

## Status at checkpoint 6

Done, in `formal/experimental/semantics`:

- **Effect fragment** (`SemFrame`, `SemEval`, `SemSystem`): effect declarations, `type I = H`,
  dispatch to the handler's implementation, instance values, pairs and pair patterns, and
  sequence `++`. Reading `++` changed one existing control (`sequence_operators`, formerly a
  gap). It now faults and holds exactly as Rust reports.
- **Write-then-read** (`SemEffectControls`): `mem` is safe over 15 states and `tail` over 13, as
  Rust reports. `zero` fails `read_back` on Rust's two-state trace (`checkReported`).
- **The link** (`SemEffectLink`):
  - `mem_agrees` and `tail_zero_agree` check that, for each handler, the source start is the
    encoded initial world. On every source state (15, 13 and 10), the source successors equal
    the steps of the hand-written Composed model.
  - `mem_reads_back` proves the property once. `tail_reads_back` carries it to `Tail` by
    `obs_subst_safety`. `zero_no_sim`: no relation makes `Zero` simulate `Mem`.
  - `step_frame` applies `keyed_frame_prog`: a step at one key leaves every other key's
    instance unchanged.
- **Counters** (`counters_pilot.spock`, 70 states in Rust and Lean). Instances start at 10, 20
  and 0, so an init swap fails `left_ok` in both, on the same trace.
  - Wrong-path (`counters_confused.spock`) and crossed-key (`counters_crossed.spock`) variants
    are rejected statically by Rust's handle discipline, so Rust reports no trace.
  - The source semantics has no such discipline. It accepts them, and replays a hand-written
    reachable violation for each.
  - Keyed isolation is a finite check over the closure. It fails on the crossed model's
    first step.

Rust evidence: `spock check FILE --json` on each fixture.

| Fixture | Model | Rust outcome |
| --- | --- | --- |
| `write_read` | `mem` | ok, 15 states |
| `write_read` | `tail` | ok, 13 states |
| `write_read` | `zero` | `State::read_back` fails, 2-state trace |
| `counters_pilot` | `good` | ok, 70 states |
| `counters_pilot` | `swapped` | `State::left_ok` fails, 2-state trace |
| `counters_confused` | | handle discipline error |
| `counters_crossed` | | handle discipline error |

Not done:

- The keyed-log observation control (item 4).
- The 625-state closure. (The bounded table key `Map<Node, ...>` that gapped the corpus models
  is read since the bounded-keys work below.)
- Receipts and the F0029 assembly on effect models. Only `checkSafe` and `checkReported` were
  exercised.
- A Composed model of the counters.

## Status at checkpoint 9

- **Source guarantee by substitution.** `tail_source_safe` proves `Safe writeRead "tail"`
  from `tail_reads_back`, which comes from the one protocol proof `mem_reads_back` through
  `tail_sim`. What it adds is correspondence, checked over a box of 256 worlds fixed by
  bounds alone:
  - the box holds the start and is closed under `M[Tail]`;
  - the source starts are the encoded start;
  - every source successor of an encoded box world is an encoded `M[Tail]` step;
  - the source `diagnose` reports nothing exactly when `got = want`.

  The box contains worlds where the property fails, so this is not a check of the property.
  `mem_safe` and `tail_safe` remain as regression controls.
- **Handle discipline.** Load refuses a model that breaks the discipline (`blockHandles` in
  `SemFrame`). `handle_refusals` covers four variants, each also rejected by Rust:
  - wrong path (`counters_confused`);
  - crossed key (`counters_crossed`);
  - dropped instance (`counters_dropped`);
  - used twice (`counters_twice`).

  The pilot fixtures and the four corpus models still load.

Hand-written correspondence for `write_read`:
- the Composed model and three handlers, about 25 lines;
- the encoders and decoders, about 45 lines;
- the box, 5 lines.

Changing the handler from `Mem` to `Tail` needed `tail_sim` (10 lines), an encoder, and the
two checks.

## Status at checkpoint 12

- **Handle admission refuses at its boundary.** `blockHandles` refuses anything it does not
  read. That covers any expression naming a handle field of `self`, an instance with an
  origin, a consumed instance, or a construct it does not look inside. `handle_refusals`
  covers five variants, all of which Rust also rejects; `counters_aliased` is the new one.
  `handle_boundary` (`counters_branch`, an operation inside an `if` branch) is one that Rust
  accepts and load refuses: incomplete, never unchecked.
- **Rust controls are automated.** `just experimental-semantics-rust SPOCK` checks all 40
  fixtures against `fixtures/rust_outcomes.json`.
- **Smaller items.**
  - `bit_operators_gap` controls `^`, `<<` and `>>`. They apply only to fixed-width integers,
    which the slice does not read.
  - `keyed_log_counts` checks that the explored `keyed_log` state lists have Rust's
    exploration counts (103 and 83). It does not prove closure. (Now `keyed_log_safe`, below.)
  - The 625-state `two_counters` closure exceeded 16 GiB under `decide +kernel` and is
    deferred.
  - Bounded table keys were still a gap (read since; see "Bounded table keys" below).

**Admission repair (after the checkpoint 12 reviews).** Five review rounds found shapes that
Rust rejects and load admitted: 6 shapes in the first round, 4 of 16 variants in the second,
4 of 26 in the third, 5 implementation mismatches in the fourth, and 3 interface and
implementation checks in the fifth. Admission is now an
allowlist of instance shapes (`blockHandles`), and every other shape is refused. These Rust
rules are mirrored directly:
- after an operation, a `require` and `one_of` are refused (`any` and refutable `let`s are
  refused everywhere);
- an operation's result is bound as `h` when the interface declares it to return `Self`, and
  as `(h, r)` when it returns a pair;
- every interface and implementation check in the table below.

The 83 review probes and variants are fixtures, with 30 more controls:
- the 7 first-round probes, refused (`probe_refusals`);
- the 16 second-round variants and 12 more controls, refused (`variant_refusals`). Two of
  them are refused by the record-literal check and the rest by the handle discipline. The 12
  are:
  - a field copy, and a copy through a bound state record;
  - a handler record in an instance field, and a handler parameter;
  - a key's name reused for its instance, and one name bound twice by a pattern;
  - a table comprehension with a constant key or over a set;
  - state fields holding instances in a tuple or a sequence;
  - a rebound key parameter, and an unused function with a state parameter;
- the 28 third-round variants and controls and 6 more controls. The refused ones are in
  `commit_refusals`, each with its full reason;
- 10 fourth-round variants, refused (`conformance_refusals`): implementations that differ from
  their interface, and `any` or a refutable `let` used as a value;
- 22 fifth-round variants and 7 more controls. The refused ones are in `trait_refusals`, each
  with its full reason;
- shapes both checkers admit: names shadowed in nested blocks, branches and quantifiers, a
  pure block beside a live instance, quantifiers after an operation, and a `require` before one.

On these fixtures and the corpus effect models, `SemAdmission` proves that `load` refuses
exactly when Rust rejects, except for eleven listed exceptions, each refused on purpose. Five
are shapes Rust admits and the allowlist refuses:
- a key bound by a `let`;
- a key parameter rebound by a `let` (two fixtures);
- `one_of` over a nonempty literal set after an operation;
- an unused function with a state parameter.

For models that bind an effect the agreement is exact: ready when Rust admits, and otherwise a
handle-discipline or record-literal refusal. The substitution theorem and `SemEffectLink` are
unchanged.

The fourth round's probes also include shapes Rust admits and load refuses, which are not
fixtures:
- an operation inside an `if` branch;
- `_` in an operation's pattern;
- `any` over a literal set as a tail after an operation;
- an `if` tail after an operation;
- a handle name shadowed by a pure `let`;
- refutable and wildcard `let`s after an operation;
- `one_of` in init before an operation.

The Rust checker's interface and implementation checks, and their counterparts at load. The
first five rows mirror `check_decl` in the effects module, which runs on every declared
interface whether or not the selected model binds it, and so does `declCheck` (the
`var6_unbound_*` fixtures bind none). The rest mirror `conforms` and the lowering's callable
table, which apply to the interfaces a model binds. Each refused fixture's full reason is asserted in `trait_refusals`
or `conformance_refusals`.

| Rust check | Lean counterpart | Fixtures |
| --- | --- | --- |
| an interface has two operations of one name | `declCheck`: two operations of an interface share a name | `var6_decl_two_ops_one_name`, `var6_unbound_two_ops` |
| a read gives no instance | `declCheck`: a read that gives an instance | `var6_decl_read_gives_instance` |
| an operation other than a read is an `action`, not `spec` | `declCheck`: an operation that is not an action | `var6_decl_op_not_action` |
| an operation without `self` returns `Self` | `declCheck`: a constructor that does not return Self | `var6_decl_constructor_not_self`, `var6_unbound_bad_constructor` |
| an operation with `self` returns `Self` or `(Self, T)`, with only `Self` or the interface's name for `Self` | `declCheck`, where the handler's name is not `Self` | `var6_q08_trait_names_handler` |
| the handler is a struct | the bound handler must be a struct | `var6_handler_not_struct` |
| the handler implements every operation | `conformance`: an operation not implemented | `var5_m06` |
| same kind (`action` or `fn`) | `conformance` | `var6_q07b`, `var6_decl_op_not_action` |
| same `spec` flag | `conformance` | `var6_q07_spec_vs_fn` |
| `self` present in both | `conformance` | `var6_q10_self_dropped` |
| a read takes `&self` in the implementation | `conformance` | `var6_impl_read_moves_self` |
| same number of parameters | `conformance` | `var6_q11_extra_param` |
| same parameter types, the handler's name read as `Self` | `conformance`, comparing paths, tuples, sets and ranges with literal or named bounds | `var5_m07`, `var6_q01`, `var6_q05b`, `var6_q09`; admitted: `var6_q01b`, `var6_q05`, `var6_q09b` |
| same result type | `conformance` | `var5_m01` to `m05`, `var6_q06b`, `var6_q12`; admitted: `var6_q03`, `var6_q03b`, `var6_q06` |
| a method is defined once per type | `definedTwice`, over every implementation of a type | `var6_q04`, `var6_q13`; admitted: `var6_q04b` |
| an operation called on an instance is one of the interface's | the result shape is read from the interface, so a call of anything else is refused | `var6_extra_impl_op_called`; admitted: `var6_q02_extra_impl_op` |

Safe-direction differences:
- `definedTwice` also counts methods of plain-trait implementations, which Rust keys apart.
- A parameter or result type with a range whose bound is not a literal or a name is refused.
- An operation implemented in an implementation other than the one for its interface is
  refused as not implemented.

What is proved about admission is agreement on these fixtures. It is not a proof that the
allowlist implies Rust's discipline in general.

**Generating the correspondence from F0029 evidence** (not started). The 256-world check
shows proof reuse, not speed, and it is hand-scoped. Generating it would need:

1. A Rust-emitted, typed encoding of the effect model. Today `EModel`, the handlers and the
   encoders are written by hand from the source (about 75 lines). The lowering already
   resolves `type I = H` and records `St.effects`, so it could emit the interface signature,
   the per-label operation sequence and each handler's operations. F0029 assembly currently
   requires `st.effects = []`.
2. A domain the evidence fixes, instead of the hand-written box. The checker's reachable
   rows (B3 capture) would serve, with `checkReported`-style certification that the rows are
   closed. Correspondence would then be checked over the rows Rust already explored.
3. A per-handler `HSim` obligation as the only hand-written proof. `tail_sim` is 10 lines
   here. The rest (`agreeAt`, the box closure and the predicate correspondence) becomes a
   receipt check, so changing the handler re-runs checks and re-proves only `HSim`.

### CP4-6: the transfer theorem and what F0029 could replace

`SemEffectTransfer.transfer_safe` is the reachability argument of `tail_source_safe` with the
handler, the box and the property taken out. `tail_source_safe` is now one application of it
(spec `tailSpec`, `dom := box`, `enc := enc tailV`, `P w := w.1.got = w.1.want`). The only
hypothesis about Rust-side evidence is the Composed guarantee `hP`. That guarantee comes from
the Composed side, not from the source semantics: `mem_reads_back` carries the read-back
property for the reference handler, and `obs_subst_safety` transports it to `tail` through
`tail_sim`. The theorem names no
handler and no model, so a different handler or model changes the arguments, not the proof.

The interface through which checked F0029 Rust capture coverage could later replace the
handwritten box is exactly the premises of `transfer_safe`:

| Premise | Today | Could come from F0029 |
| --- | --- | --- |
| `dom : List σ` | `box`, 256 worlds written by hand (`range4`) | the reachable rows Rust captured, decoded into worlds |
| `enc : σ → Val` | `enc tailV`, written by hand | the encoder of the typed model F0029 emits |
| `hinit` (coverage of starts) | `tailCorresponds` start check, by `decide` | the receipt that the captured initial rows are the encoded initial worlds |
| `hclosed` (closure) | `boxClosed`, by `decide +kernel` | the receipt's closure certificate over the captured rows, from a `checkSafe`-style check (`checkReported` only verifies a failure replay, so it does not establish closure); the F0029 capture interface for `hclosed`, `hsucc` and `hdiag` needs the latter |
| `hsucc` (correspondence) | `tailCorresponds` successor check over `box` | a check of each captured row's source successors against the typed model's steps |
| `hdiag` (diagnosis) | `tailCorresponds` biconditional on `diagnose` | the same check, over the captured rows and the property's predicate |
| `hP` (guarantee on `spec`) | `tail_reads_back`, from `mem_reads_back` and `tail_sim` | unchanged: proved on the Composed side |

Replacing `box` means a checked receipt that supplies `dom` with `hinit`, `hclosed`, `hsucc`
and `hdiag` already discharged. `transfer_safe` consumes them as they are.

Obligations that stay handwritten and per-handler or per-model:

- the `EModel` (labels, per-label operation sequence, `Spec` through `toSpec`), until F0029
  emits a typed effect model (assembly still requires `st.effects = []`);
- the handler (`mem`, `tail`) and the encoders and decoders (`memV`, `tailV`, `dec`);
- the simulation `HSim R tail mem` (`tail_sim`, 10 lines) and the initial-instance relation;
- the base guarantee for the reference handler (`mem_reads_back`) and its transport to the
  substituted handler (`tail_reads_back`);
- the predicate `P` and its tie to `diagnose` (checked per row, but chosen by hand);
- the choice of `ctx`, the starts and the closure bound;
- whether the captured rows are complete: coverage of Rust's exploration is only as good as
  the capture, and nothing here proves the capture is the full reachable set.

The control is unchanged in meaning. `Zero` has its own valid specification and source
correspondence, but it cannot supply the read-back guarantee `hP`: `zero_no_sim` shows no
simulation exists from `Zero` to `Mem`, so `transfer_safe` has no `spec` and `P` to take for
`Zero`. The failure is specific to `hP`; it is not evidence that correspondence fails in
general. Dropping `hsucc` or `hinit`
from `transfer_safe` fails to compile (checked in detached scratch worktrees: an unknown
identifier where the proof uses it), and a `tailCorresponds` check with `zero` in place of
`tail` evaluates to `false`. This section does not generalize any of these checks.

## Risks

- **Cost.** 625 states under `decide +kernel` has not been measured.
- **The link is per fixture.** Decoding source values to Composed worlds, and comparing
  successors state by state, proves the link only on the states checked. A generic link for
  every effect model is the larger question this pilot is meant to size.

## Bounded table keys

The generated check reads a table whose key type is a range, at every key and every value.
Rust checks such a table in one of two ways. A table with at most 64 keys gets a slot per key,
and a key outside its slots is reported as the field's type check failing. A larger table is
checked whole, key by key (`Plan::Map`). Both report the same failure: the field's type check,
named by the field, on the state that holds the key. Load used to treat a bound on a table
key as a gap, which left the corpus effect models without a verdict.

`bounded_keys` (in `SemEffectControls`, fixture `bounded_keys.spock`) checks:
- `within`: safe over the 6 states Rust reports;
- `at_init` and `at_step`: keys 2 and 3 in a `Map<0..2, ...>`, at the initial state and after
  one step;
- `big_key`: key 100 in a `Map<0..100, Int>`, which Rust checks whole;
- `value_past`: a value past its range at a key within;
- `with_invariant`: the key check beside a false invariant, named first.

Each failure is checked on Rust's trace with `checkReported`.

With the keys read, `keyed_log_safe` replaces `keyed_log_counts`: both corpus `keyed_log` models
are `Safe`, checked by `checkSafe` over the 103 and 83 states Rust reports (about 17 s and
5 GB for both). The 625-state `two_counters` closure is still deferred.

`bounded_nested_keys` checks bounded keys inside other types: a table in a sequence
(`bounded_nested.spock`) and a table in a handler instance's field (`bounded_handler.spock`).
Each `within` model is safe over the 3 states Rust reports, and key 2 fails the check on
Rust's trace in both. Rust names the field that holds the instance (`State.t: Marks`); the
source semantics names slot 0, the generated check, which is how it names every type check.

`bounded_pair_keys` checks a table keyed by pairs (`bounded_pairs.spock`). Three pieces made
it readable: `typeBound` reads a pair type's two parts; a binder domain may be a pair of
scalar types, whose elements are the pairs in lexicographic order (Rust's order on tuples, and
its slot order); and a table may be built over a pair pattern, `{ (a, b) -> e for (a, b): T }`,
whose key expression names the pattern's two names in order. `within` is safe over the 15
states Rust reports, and a key outside `(Node, Node)` fails the check on Rust's trace, over a
name bound to pairs and over a pair pattern.

`checks_keys_in_range` (in `SemVerdict`) carries the key check out of the generated check, for
every model rather than on fixtures: at a state that passes the mandatory checks (`Checks`), a
state field whose declared type is a table keyed by a range holds only integer keys within the
range. Its steps: `generated_present` (a field whose type states a bound makes the check
present), `generated_within` (a passing check reads each such field with `withinType`), and
`checkValue_map_keys` (a table passes the range check only if every key is in range). With
`closure_mandatory`, it holds at every state of a closure that `checkSafe` accepts. It needs a
direct state field of type `Map<range, _>`, so it applies to `keyed_log` and to the
`bounded_keys` `within` model, but not to `bounded_pairs` `within` (pair keys), `bounded_nested`
(a sequence of tables) or `bounded_handler` (a table inside a handler instance's field).
`bounded_keys_in_range` instantiates it on `bounded_keys` `within`: it discharges the field,
bound and key-type hypotheses on the loaded model and takes the checks from `closure_mandatory`.

The pair pattern is read only where Rust agrees. The key must name the pattern's two names in
order, and the two names must differ. Rust rejects a key in the other order (`pair_key_order`,
`{ (b, a) -> 0 for (a, b): ... }`) and a key naming a variable the pattern does not bind
(`pair_key_name`, `(a, c)`); both are gaps at load (`pair_pattern_refusals`), and the
admission table (`SemAdmission`) fails if either guard in `support` is removed, since load then
reads a program Rust rejects. A repeated name (`pair_key_repeat`, `(a, a)`) is accepted by Rust
and refused here on purpose (a conservative gap at the binder, an `EXCEPTIONS` entry in
`rust_controls.py`); the admission table fails if the distinctness check goes. A pair pattern in
a quantifier (`pair_quant`, `any (a, b): ...`) is accepted by Rust and loads; its step is a gap
(`pair_quant_gap`).

Still gaps: a pair pattern in a quantifier binder (`any (a, b): ...`), tuples other than
pairs, pairs of non-scalar types as binder domains, and the other type shapes `typeBound`
does not read.

### Corpus accounting

The semantics carries three corpus effect models, each with a table keyed by `Node = 0..2`.

| Model | Rust | Source semantics |
| --- | --- | --- |
| `keyed_log` `mem` | ok, 103 states | `Safe`, closure of 103 states (`keyed_log_safe`) |
| `keyed_log` `tail` | ok, 83 states | `Safe`, closure of 83 states (`keyed_log_safe`) |
| `two_counters` `m` | ok, 625 states | loads; the generated check is present and holds at the start (`corpus_bounded_keys`); the closure is not checked (it exceeded 16 GiB under `decide +kernel`) |

Before this work, all three were gaps at the bounded table key. No other corpus model is
imported by the semantics (besides `specs/lost_update.spock`, which has no table key bound), so
this account claims nothing about the rest of the corpus. `typeBound` also reads every payload
type of a variant now (`anyRes` no longer stops at the first bounded one), so an unread payload
type is a gap whatever the others give, as in the `Map` case.

The checkpoints, in order: keys read and their controls (`bounded_keys`); `keyed_log_safe`;
keys in sequences and handler instances (`bounded_nested_keys`); pair keys
(`bounded_pair_keys`); the general statement (`checks_keys_in_range`); this account
(`corpus_bounded_keys`).

