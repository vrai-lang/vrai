# #579 · action generation from structural evidence

**Decision at checkpoint 4.** Continue on the evidence path. For the
selected family, the existing producer already constructs the action
and the proofs needed after cutover. It needs no expected action, proof
search tactic or recording tables. Keep the established production proof
as a separate comparison on publish. The experiment gives no reason to
generate a second derivation of every site lookup in that comparison.

## Dependency diagram

```mermaid
flowchart TD
  G[Exported graph and model name] --> D[DriverSelect and Machine.produce]
  D --> P[Resolved Program and Derivation.next]
  R[Raw.produce and Raw.Checked] --> L[Piece.raw]
  C[Lexical context] --> F[Piece.ref]
  L --> V[ValueIn]
  F --> V
  V --> P
  P --> B[Body.emit, Body.typed, Body.preserves]
  B --> M[Checked.model, Checked.typed, Checked.successors]
  D --> N[ParametricInput reindexes the checked plan]
  N --> A[FamilyActionEvidence.evidenceStep]
  M --> A
  G -. current checker .-> T[Check.St, recorded types and resolutions]
  T --> U[FamilyTranslated and production stepActOf]
  U --> E[FamilyAgreement.allOutcomes]
  B --> E
  E -. compatibility only .-> X[FamilyActionComparison.comparedStep]
  A --> X
```

The [standalone module](../../formal/experimental/f0029/FamilyActionEvidence.lean)
imports only `ParametricInput`. It fails elaboration if either
`Surface.Check.St` or `Pipeline.Surface.Tr.stepActOf` is in its environment.
It uses the same graph decoder and selection as the experimental driver.
For this pilot `evidenceAnchor` checks that the raw selection is unchanged,
the original graph is recovered at the positive anchor and no additional
inductive list has changed the request.

For every positive size, `evidenceStep` links four facts. Production of
structural evidence succeeds on the resized graph. The emitted action
equals the checked model's next action. It has the computed state type
under the receiver environment. Its evaluation on **every** input equals
the independent source interpreter's entire successor list and fault bit.
That includes malformed and invariant-violating inputs. The result uses
neither checker success nor an expected target as a premise.

## One action traced

The fresh export of `publish.spock`, selection `workers`, matched the
accepted two-worker export byte for byte. The following trace is from
inspecting `checked.proof.next`. No trace is supplied to the proof.

| Operation | Structural evidence and existing rule |
|---|---|
| Select the actor | [Body.over](../../formal/experimental/f0029/ModelEvidence.lean) with `ValueIn.primary` emits `oneOf` over the ordered atom domain for size n. |
| Bind the method argument | [invoke](../../formal/experimental/f0029/ModelResolve.lean) evaluates the actual in the caller via `Body.call` binding `#arg.w`, then binds the formal `w` with a second call. Both lower to `letAct`. |
| Check the guard | `Body.require` consumes `disj` of `eq` on `index (left self) w` and the Waiting tag, and `member w (right self)`. The guard result has Boolean shape. |
| Read leaves | [elaboratePiece](../../formal/experimental/f0029/ModelPiece.lean) resolves the receiver and atom locals as `Piece.ref`. Each nullary phase constructor wraps a raw Boolean payload in `inl` or `inr` and `brand`. `Piece.raw` carries `Raw.Checked`. [Production](../../formal/experimental/f0029/Production.lean) supplies source origin, scope and the producer/read correspondence. `Piece.typed` and `Piece.preserves` use those checked leaves and scalar lowering. |
| Update and return | `Body.give` consumes `join` of the updated map and the union of the old set with a singleton. [ValueIn.emit, typed and preserves](../../formal/experimental/f0029/ModelLower.lean) recurse over these children. The corresponding `Body` rules assemble the ordered action. |
| Lift to the family | [ModelMeaning](../../formal/experimental/f0029/ModelMeaning.lean) supplies model typing and exact successor semantics. [ParametricInput](../../formal/experimental/f0029/ParametricInput.lean) proves fresh labels, unchanged resolution, successful reindexing and the exact size. |

## Cutover accounting

Keep the source selector, layout and origin checks, lexical environments,
typed evidence, checked scalar lowering, independent evaluation, family
domain and anchor proofs. These supply the reusable result. The existing
checked integer and fuel settings, core types, value representation and
ordered fault semantics are part of its contract. The [#578 comparison
rules](f0029-family-evaluation.md) remain useful where two independently
produced actions need comparison. They are unnecessary for emission.

The following dependencies belong to the current publish comparison.
They can leave the generation path when recording is retired. The
corresponding source-level obligations for scope, identity, typing,
calls and effects still apply.

| Current dependency | What consumes it |
|---|---|
| `Check.run false`, `checkModelInfo`, selected model, pending work and recursion checks | [Routed](../../formal/experimental/f0029/FamilyRoute.lean) connects the returned checker state to behavior, state layout and the selected next declaration. |
| `monoDone`, `patTy`, `typed`, `tyAt`, `resAt`, `resClash`, `refs`, `stepped` | [Log](../../formal/experimental/f0029/FamilyBodies.lean) tracks body checking. [entriesAt](../../formal/experimental/f0029/FamilyLookups.lean) projects only type, resolution and pattern tables for span lookups, including the recorded model references. |
| Empty `monoTy`, `monoRes`, `monoPat`, `monoWant`, `wantAt` and `atomBases` | `Ordinary` and `ordinary_reads` justify unspecialized reads, no requested coercion and the ordinary atom domain. |
| `types`, `opaqueTys`, `fnDefs`, `callables`, `fxOps`, `derived`, empty `effects` | [TranslationState](../../formal/experimental/f0029/FamilyChoiceTr.lean) and [lookupAt](../../formal/experimental/f0029/FamilyUpdate.lean) recover layout and call targets, including the string-keyed tables. |
| Handwritten terms, lookup lemmas, guarded return and action assembly | `FamilyTestTr`, `FamilyCondition`, `FamilyValueTr`, `FamilyPublishStep` and `FamilyTranslated` establish the old translator result. Only [the comparison](../../formal/experimental/f0029/FamilyActionComparison.lean) uses this branch of the diagram. |

`comparedStep` links the actual successful `stepActOf` result to the
generated action through the shared source semantics. At the anchor,
`publishBindings` proves that the two syntax trees differ. Production
binds the argument once, while structural evidence binds it twice.
Demanding literal equality would reject a valid translation. The
compatibility proof still relies on the existing handwritten production
derivation. This gate does **not** generate that derivation for new inputs.

## Measurements and remaining work

Local sequential Lean 4.37.0 checks used the delivery wrapper, one thread,
cached modules and fresh exports. The two standalone runs compiled
`InductionSelect`, `ParametricInput` and the identical action module.
Times are wrapper wall seconds. Peak is the largest individual process in
decimal MB. Export time and installation are excluded.

| Check | Seconds | Peak MB |
|---|---:|---:|
| Publish, accepted #578 comparison baseline on cached translation | 2.72 | 1,126 |
| Publish, standalone evidence including selection and reindexing | 3.40 | 1,071 |
| Of which the action module | 1.01 | 1,031 |
| Bounded publish, standalone evidence including selection and reindexing | 2.84 | 1,096 |
| Of which the identical action module | 0.77 | 1,033 |
| Publish, additional compatibility theorems on cached #578 results | 1.12 | 1,072 |

The baseline and compatibility measurements reused the #578 aggregate
translation with a scratch import alias. They exclude the cost of
producing that translation. All six new axiom reports used only
`propext`, `Classical.choice` and `Quot.sound`. Adding the production
translator import to a scratch copy failed at the dependency check on
`Surface.Check.St`. The separate-module host gates are
`experimental-action-evidence` and `experimental-family-passes`.

Handwritten inputs to the standalone path are the source and selection.
The shared proof has no field names, binder names, guard, update,
expected target, family-specific lemma or production table. It retains
the existing positive canonical-label family restrictions and requires
a supported closed request. The fixed host layout, method interface
and lexical grammar for the blind trial are explicit in the
[author sheet](f0029-action-grammar.md). Give the author only that sheet.

## Checkpoint 12 reassessment

**Continue with structural evidence for the blind trial.** On
[withdraw](../../formal/experimental/f0029/fixtures/withdraw.action) the
standalone path needed zero handwritten typed terms and zero new proof
obligations per action. The three Lean inputs are byte-identical to
checkpoint 4. This covers the entire worker choice, call, guard, map
write, unchanged set and record return at every positive size. The
existing producer and preservation lemmas do the work without a tactic.

| Boundary | Handwritten information remaining |
|---|---|
| Independent author | One UTF-8 declaration under the frozen grammar. The coordinator supplies its SHA-256 over the exact bytes. The existing `ModelResolve.visit` budget is 256 per expression, consumed recursively. |
| Fixed trial harness | The worker and phase types, record layout, all-Waiting initializer, two-worker anchor, `workers` selection, call from `next`, `recorded` invariant and default deadlock policy come from `fixtures/publish.spock`. The harness replaces the method and dispatch name. It checks the interface and export. Grammar membership and novelty are reviewed separately. |
| Checked generation | `DriverSelect` as `InductionSelect`, `ParametricInput` and `FamilyActionEvidence` use the selected graph. No action-specific hint, branch, lookup table, proof edit or target term enters this path. |
| Development observations | [FamilyWithdrawControls](../../formal/experimental/f0029/FamilyWithdrawControls.lean) supplies concrete inputs and expected outcomes only after generation. It is absent from the blind recipe. |
| Current recording translator | The separate publish comparison still requires the handwritten checker facts and production term described above. There is **no** new `stepActOf` success theorem for withdraw or an arbitrary declaration. The durable comparison is with the structural source interpreter. |

At `b4775db52` a fresh local sequential run with the same wrapper and
cached modules took 2.75 s for the three generation modules (1,070 MB
peak), including 0.80 s for the action theorem. The development controls
added 1.59 s (1,073 MB peak). All ten axiom reports used only the
standard three. These figures exclude export and host installation.
The initial state really deadlocks. Enabled inputs distinguish order
and exercise an invariant violation. A partial map produces a successor
and a fault together. The semantic clause rejects guard removal, reversal,
duplication and a size change that preserves that successor but loses the
fault. Generating this action establishes no safety certificate.

The recipes live in `formal/experimental/f0029`. The seven
`experimental-action-trial-test` tests use the real exporter. The host
development regression is `experimental-action-withdraw`. The separate
`experimental-action-trial` recipe takes the lane runner, module directory,
exporter, declaration path, committed digest and unused absolute output
path in that order. It creates a fresh directory, captures the combined
log and exit status, and refuses reuse. After export, `input/input.json`
identifies the declaration, assembled source, graph, selection and three
Lean inputs. The harness checks a second export byte for byte. These
checks are operational evidence outside the Lean theorem.

## Blind trial freeze, checkpoints 13–16

The implementation, supporting lemmas, dependencies, harness and recipes
are frozen at `1099415a402b0795e197e8ce3ad57ac574c1e674`, Git tree
`ecfa230408a7329b76bda7720fee1edad59a2b3f`. The author receives only the
[revision 1 sheet](f0029-action-grammar.md) from `6c9357d0e` and the
expression budget of 256. The sheet is unchanged at the freeze. Before
disclosure the coordinator records the SHA-256 of the original declaration
bytes on #579. No newline conversion or reformatting is allowed.

### Dependency record

The local source inventory follows project imports from
`FamilyActionEvidence`, resolving `InductionSelect` to `DriverSelect.lean`.
It includes 103 modules, three trial inputs and 100 cached dependencies.
The only project module in this set whose name starts with `Family` is
`FamilyActionEvidence`. The seven explicit toolchain imports are
`Lean.Data.Json`, `Lean.Elab.Command`, `Lean.Elab.Deriving.ToExpr`,
`Lean.Elab.Tactic`, `Lean.Util.CollectAxioms`, `Std.Data.String.ToNat`
and `Std.Data.TreeSet`. The static inventory complements the environment
guard and the axiom checks. It does not attest how cached objects were built.

Local SHA-256 fingerprints before disclosure follow. For each module set,
sort by dotted module name and hash the concatenated UTF-8 lines, each
containing the lowercase file SHA-256, two spaces, module name and LF.
The toolchain is Lean 4.37.0 with Python 3.14.7 and just 1.50.0.

| Input | SHA-256 |
|---|---|
| Grammar | `4fb71c88373294238de3c4e65ae286a257fb5edc6b6e7c5347bc82f1c982e40e` |
| Project sources, including the three trial inputs | `269684959317dacdabd476a69361dd9403e1e41f899131028d9d8141da27ab6a` |
| Cached project dependencies, 100 oleans | `252b770ee7e68fdc0970a1b7979e57419cfd1cc131410ab22dc41cdf7da7e7b0` |
| Surface exporter | `6e66828b4194e594a87790b4a4dd31b22ffbe6fbeb2d25e1c34b998d529fac34` |
| Lean executable | `c7da4c1b7adf0834e19aff92bf06da80172405a93f54964b4abbe820366a96de` |
| Lane runner | `349e290f28b86d391af5597898e33c20ed9a2e366aa563d34e527ab9fa0e8dc3` |
| Lean guard | `237a7199ad051b73d93cb6789884708390d42f640e1a23941f4be64de9ab97cb` |
| Trial justfile | `ea3822b08b1d64a925969885277e42c2de89093b189f6872736deba0c1255abf` |

### Invocation and first result

Use the frozen `experimental-action-trial` sequence once. The only
action-dependent arguments are the declaration path and sealed digest.
Use a fresh private directory. Run `experimental-action-trial-input`
once, then the three `_compile-action` leaves in order from the proof
directory. The local lane calls the guarded wrapper directly for each
leaf because the sandbox blocks nested lock acquisition. Keep the
recipe's argument vector, proof-first module path, single thread,
16,384 MiB limit and warnings as errors. Recheck the 14 GiB free-space
floor before each build. No other input-specific checks or builds
precede the trial.

Keep the first log, exit status, inputs and all available artifacts even
on refusal or failure. Stop at the first failed stage. Never overwrite or
repeat the trial. Report infrastructure failures separately. A repair
after reveal counts as a blind miss and requires a new holdout. Run
corruption controls separately. The existing publish comparison tests
semantic agreement where available. No syntax equality is required.
Independent full-family certification through the installed driver (#576),
the Rust evidence bridge and signed claims remain separate.

## Blind result

The [independently authored declaration](https://github.com/vrai-lang/vrai/issues/579)
passed on the first and only trial. Its guard tests both ways in which
Sent status and set membership can agree. It writes Sent and leaves
the set unchanged. Publish grows the set. Withdraw writes Waiting.
The combination of inequality, negated membership and the second
conjunctive branch was new. The frozen implementation took **zero**
handwritten target terms, proof edits, hints or retries for this action.

The first export selected `workers` with labels `w1` and `w2`, methods
`State::init` and `State::next`, and sole request `State::recorded`.
`evidenceAnchor` and `evidenceStep` establish the original selection
and typed action with exact successor and fault agreement for every
positive worker count, on every input. The theorem begins at the exported
graph. The coordinator recorded the seal before disclosure. All eight
local fingerprints matched before execution.

| First-run artifact | SHA-256 |
|---|---|
| Declaration | `314e712ab9a7bd7a686e5652151d1f3047c1798e17bb7ab20291814771fc6b54` |
| Assembled source | `035cce477d43a6bd781cb90fb73456b4350f79b6c7c2e6e5240900778fa883eb` |
| Surface graph | `9c943b3436273d1554d6815deb45d73050d275f90b517dfe6a36014e7f11c545` |
| Combined log | `c39b4148b6469764dfa0d8ef76c483bba562943641ae4950473be21338b6e735` |

Input preparation and each leaf exited 0. The disk checks reported
17,840,000 KiB free on both paths before each leaf. Times below sum
sequential wrapper measurements, excluding export, installation and
building cached dependencies. Peak is the largest individual process.

| Run | Wall seconds | CPU seconds | Peak bytes |
|---|---:|---:|---:|
| Trial, InductionSelect | 1.066190 | 0.925937 | 1,062,060,032 |
| Trial, ParametricInput | 1.064137 | 0.975219 | 1,095,483,392 |
| Trial, FamilyActionEvidence | 0.763365 | 0.692299 | 1,035,468,800 |
| **Trial total** | **2.893692** | **2.593455** | **1,095,483,392** |
| Separate selector and anchor controls | 3.228689 | 3.097387 | 1,107,345,408 |
| Separate dependency audit | 0.558621 | 0.430452 | 954,630,144 |

### Separate controls and audit

The [control recipes](../../formal/experimental/f0029/action-controls/justfile)
use new directories. The `test` recipe takes absolute paths to the lane
runner, modules, exporter, original declaration and fresh output. It
requires all three input hashes above, then compiles only the selector
and [anchor controls](../../formal/experimental/f0029/action-controls/FamilyHoldoutControls.lean).
The development declaration was rejected before export. There is no
dependency on the first trial directory.

At two workers the unchanged action has two distinct ordered successors
from the initial state. Two Sent members instead give two identical
stutters. If each worker's phase disagrees with membership, both block.
An absent second map row retains the first result alongside a fault.
Lean proves seven corruptions disagree with the independent source
interpreter. Removing the guard enables blocked workers. Removing the
membership negation suppresses initial moves. Returning the input keeps
the initial count but loses the write. Reversing the list, deduplicating
stutters and duplicating the action change order or multiplicity.
Emitting for one worker loses just the fault on the partial map.

**The harness is unsafe at two workers.** `oneStepViolation` proves
the first worker moves from Waiting to Sent with the set still empty.
The sole request changes from true to false on a reachable transition,
giving `¬ Safe checked.model` for the structural model. The author was
asked for an action without a safety property. This counterexample
illustrates why the blind pass cannot issue a safety receipt.

The `audit` recipe takes the lane runner, frozen local modules and fresh
output. [AuditImports](../../formal/experimental/f0029/action-controls/AuditImports.lean)
loads the three templates' external imports without a model. Lean's
environment yielded 100 project dependencies. The 100-object and
103-source hashes matched the freeze. Neither recording declaration
was present. A separately rebuilt cache may have different object bytes.
The two trial reports, eight anchor-control reports and four reports
for `Body.typed`, `Body.preserves`, `Checked.typed` and `Checked.successors`
all contained only `propext`, `Classical.choice` and `Quot.sound`.

## What remains for #576

The pilot removes per-action proof authoring within one fixed layout.
The [tcommit baseline](f0029-family-tcommit.md#marginal-cost) counted 11
family-specific modules, 55 theorem declarations and 12.79 seconds
for production translation, evaluation and endpoint checks. A comparison
of those costs with 2.89 seconds for one structural action would conflate
different guarantees. The full-family marginal cost remains unmeasured.

1. Extend evidence generation to initialization and invariant predicates.
   Check the full initial list, faults and nonemptiness on safe inputs,
   generated checks, ordered request occurrences and predicate faults.
2. Establish the production connection under [#549](https://github.com/vrai-lang/vrai/issues/549).
   Only publish has the separate handwritten semantic comparison here.
   The blind run supplies no checker-success or `Frontend.tr` theorem.
   Preserve selection, policy, domains and semantics without depending
   on recovery of recording tables.
3. For [#576](https://github.com/vrai-lang/vrai/issues/576), take a fresh
   independently authored protocol through automatic installed-driver
   selection and production `ElabSafe` for every positive size with no
   family-specific Lean. Measure full proof cost against tcommit, check
   corruptions and a reachable mutant violation, and measure the ordinary
   uncached Rust path. Neither the protocol nor the Rust benchmark was
   part of this trial.
