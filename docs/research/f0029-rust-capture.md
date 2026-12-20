# Experimental F0029 Rust capture design

B3 implementation notes for [#585](https://github.com/vrai-lang/vrai/issues/585).
The [interface](f0029-rust-evidence.md) and [schema](f0029-rust-evidence.schema.json)
are frozen at `b015b197f`. The design below distinguishes the planned
acceptance tests from the [initial refusal](#16-installed-readiness)
and the [installed acceptance gate](#24-installed-source-verdicts).

## 5. Select the installed path before search

Build the experimental B3 installation with a dedicated opt-in Cargo
feature on `spock-cli` that enables `experimental-certified-run`. In
that build dispatch the existing **strict pair** of flags in
[`check`](../../spock/crates/spock/src/main.rs#L586-L603) to a new
`certified_strict` submodule. Keep the legacy installation on its
current feature set. Choose the path in the binary so removing a checker,
changing a working directory or supplying a different file cannot select
a weaker checker. Preserve ordinary check, observation-only and proof-only
dispatch. No additional CLI spelling goes into the #581 classifier.

The Rust parent owns the invocation from selection through reporting.

1. Retain the original OS arguments and working directory. Read the
   supported long options in order, including both strict flags, model
   and any explicit root. Preserve each value even with the equals form.
   Cross-check against the CLI's parsed selection. Reject conflicts,
   extra inputs, ambiguous tokenization and lossy text conversion.
   Never derive `options` from the collector's filtered arguments.
2. Validate the original file and directory spellings with the filesystem
   before path normalization. Check the canonical entry under the resolved
   root and keep both spellings for revalidation. Apply the [existing
   selection rules](../../spock/crates/spock/src/certified_strict.rs#L285-L317)
   including the default root. Reject path aliases that cannot round trip.
3. Generate a fresh nonce in the parent. Pin the installed executable,
   inventory exporter, build and verifier inputs under the installation
   root. Keep the expected capability and reviewed inputs independent
   of the submitted evidence. An installation built for capture alone
   cannot issue. Damage to a verifier advertised as installed is an
   evidence failure.
4. Consume that selection once to launch the explicit search. Only the
   owning parent retains the raw process output. No path accepts a saved
   packet, re-enters selection or launches a replacement search.

Test both installation profiles and the ordinary build. In the B3 build
exercise both model names, reordered options, an explicit root and
equals-form values. Check that changing the *recorded* order alone
fails against a retained call even when the effective settings match.
Include file followed by slash, dot or parent traversal, a symlink
followed by parent traversal, and a changed root target. Refuse or
select the filesystem's actual target, never a lexical substitute.

## 6. Freeze sources, lowering and obligations

Use the [collector's freeze protocol](../../spock/crates/spock/src/certified_run.py#L106-L137)
with the strict CLI's independent [local lowering](../../spock/crates/spock/src/certified_strict.rs#L330-L414).
Keep the original graph, private snapshot and checker work directory
separate. A temporary directory owns the copies until the last comparison,
including on refusal.

| Stage | What the parent retains and checks |
| --- | --- |
| Original | Resolve the selected entry and read every reachable UTF-8 file byte for byte. Record root-relative file names, ordered file table and sorted resolution edges including use spans and resolved items. Compare the independently loaded program and [inventory export](../../spock/crates/spock_types/examples/surface_ast_dump.rs#L112-L141). Reject duplicate paths, escaping imports and a missing or ambiguous selection. |
| Snapshot | Copy only those bytes under the same root-relative names. Export again with the fixed environment and load through `spock_types::load_entry` with `Constants::Bound`. Require identical graph including AST spans, files, edges, model list, selected bindings, inventory and program. Normalize only the file table's root prefix. |
| Child | Search in the snapshot. Compare every observed import read to the retained file map. Require each completed graph read to account for its own imported files and edges. Check the observed entry bytes, selected model, program and bindings before constructing the packet. |
| Return | Re-resolve the original arguments, re-export and lower again. Compare the original and snapshot bytes, paths, edges, full program, inventory, options and pins to the parent record. Repeat after the checker exits. A new file shadowing an imported item can change an edge without changing any retained bytes. |

The exporter emits binding events for *all* models it can lower.
Require exactly one for the selected model. Compare the full tuple
`[model, consts, types]` to the parent's program and later to the
child's program. An empty CLI override map says nothing about the
model's concrete atom sets. In [lost_update](../../spock/specs/lost_update.spock)
the two requests name the same declaration but bind different sets.

Construct the [typed inventory](../../spock/crates/spock_report/src/evidence.rs#L409-L460)
from the parent's program before launch. Check indices before narrowing.
Match each IR function to its declaration using the file table and byte
span. Compare the ordered qualified names with the selected export.
Retain the entire graph for the consumer to resolve written occurrences.
Include initialization and type checks explicitly. Refuse out-of-slice
obligations or ignored settings before projecting the inventory.

Test against a second model with the same predicate, a changed guard
with the same state count, a byte-only edit, changed import resolution,
and a list with the same declaration in positions zero and two.
For each substitution keep the original parent record and recompute
all sender-controlled hashes. Compare the underlying objects as well
as their digests.

## 7. Observe one explicit search

Retain the exact [collector child arguments and environment](../../spock/crates/spock/src/certified_run.py#L106-L113)
in the parent. Start the pinned executable in the private snapshot with
a cleared environment plus that allowlist and fresh `VRAI_CAPTURE`.
Capture both streams concurrently and keep the actual process status.
On timeout or interruption terminate and reap the child. Never infer
the process exit from JSON. Preserve the streams until final comparison.

Reuse the #273 event stream. Check event multiplicity and order by
producer, including each group of import reads ending in `edges`.
Reject malformed, unknown or duplicate singleton events, trailing
data, duplicate JSON keys and lossy conversions. Keep ordinary diagnostics
as bytes in the capture digest.

| Observation | Independent comparison |
| --- | --- |
| One [input](../../spock/crates/spock/src/suite/run.rs#L250-L257) | Match entry, root, model and exact source to the parent. Check all graph reads as in section 6. |
| One new private execution event | At [`search::run`](../../spock/crates/spock_engine/src/search.rs#L1773-L1838), before compilation, observe the post-lowering program, its `total_actions`, mode, backend and effective search options. Require plain check on the VM with the frozen options. |
| Zero or more [frontier rows](../../spock/crates/spock_engine/src/search.rs#L2115-L2130) | On success require a nonempty duplicate-free cover of size `distinct` in capture order. On violation require zero cover rows. No extra retention or instrumentation inside expansion. |
| One [result and IR](../../spock/crates/spock/src/suite/run.rs#L333-L352) | Match nonce, file table, selected model and full settings including cache and GPU. Require fresh execution. Decode `spock_engine::Report` and `spock_ir::Program` with exact serialized field checks. |
| One public report | Reconcile the [CLI projection](../../spock/crates/spock/src/suite/report.rs#L329-L365) with the typed outcome, exit, counters, plain seen set, depth series, unchecked list, predicate and entire rendered trace. Public timing is a measurement. No floating-point value enters the packet. |

The [suite event](../../spock/crates/spock/src/suite/run.rs#L347-L350)
serializes the **loaded** program after search returns. The engine
can [transform it](../../spock/crates/spock_engine/src/search.rs#L859-L874)
and [lower properties](../../spock/crates/spock_engine/src/properties.rs#L336-L361)
before compilation. Check the actual compiler input against both the
loaded and independently lowered program. [Serde skips the total
action list](../../spock/crates/spock_ir/src/lib.rs#L104-L110), so compare
the observed list to both the parent's list and `compute_total_actions`
on the decoded IR. Fail closed on disagreement. Keep this event inside
the opt-in collector and its raw stream digest. The wire program stays
unchanged. Compilation and process observation remain trusted.

Only `Ok` with exit 0 or `InvariantViolated` with exit 12 can produce
a packet. For the latter, retain the observed identity together with
the qualified name and raw trace. Form each tagged row from the program's
state type and the corresponding trace fields. Keep order and repeats.
Never rebuild a row from displayed JSON. Keep labels and arguments as
observations outside the state-path theorem.

For checkpoint 12 compare the retained streams from each unchanged
selection with the [existing collector reader](../../spock/crates/spock/src/certified_run.py#L172-L219)
on the same invocation. Supply its expected inputs from the pre-search
snapshot. This is a cross-check without another search. Test missing
and doubled execution events, a changed total action list, a cache hit,
a forged exit and a changed public trace even with a fresh stream digest.

## 8. Check the handoff and refuse incomplete evidence

### Consumer dependencies

Since the interface freeze the [#581 classifier](https://github.com/vrai-lang/vrai/blob/50e0c4d45fc07a16a9bcc82a66124b4509e84126/formal/experimental/scope/ScopeClassify.lean#L344-L374)
has added `engineLinked`. Require exactly the two bare flags, the
selected model and at most one root. Preserve order when reading the
call and reject repeated options. Keep repeated invariant requests.
The [binding](https://github.com/vrai-lang/vrai/blob/50e0c4d45fc07a16a9bcc82a66124b4509e84126/formal/experimental/scope/ScopeReceipt.lean#L72-L101)
derives its mode from those options. No extra field is needed.

The [source verdicts](https://github.com/vrai-lang/vrai/blob/2af976c87b64acfec4cd4b259baef0e8f2f1635f/formal/experimental/semantics/SemOutcome.lean#L56-L100)
also require plain `Check.checkModel` with the flag set to `false`.
The source branch still uses the classifier at `64068248c`. B1/B2
must demonstrate composition on one pinned revision, including F0020
and the exact observed rows. Neither branch alone establishes readiness.

### Acceptance boundary

Keep the typed parent record and raw streams private. Reconstruct the
expected fields from that record. Stage exactly one `rust-run.json`
in a fresh private directory, retain its bytes and SHA-256, and check
every field against the independent inputs. Reject pre-existing replies,
symlinks, duplicate keys, extensions, coercions and trailing data.
The checker can read only data as its request. The installation selects
the proof inputs, expected endpoint, dependencies and audit.

The pinned B3 checker wrapper owns the [strict acceptance
marker](../../spock/crates/spock_report/src/evidence.rs#L1006-L1026)
on stdout. Emit it only after the consumer succeeds and its audited
endpoint and `claim.json` pass verification. This leaves the B1/B2
interface unchanged. Require **both** the actual successful process result
and an exact valid reply. Never manufacture the marker from the file.
Re-read staged bytes, recheck custody and compare the reply's input
digest, model and nonce before considering the result. Remove private
files on every exit. No candidate leaves the parent on failure.

| Observed search | Required checked reply and report |
| --- | --- |
| Complete | Closure with entry count equal to the retained cover length and distinct count. Credit the full ordered inventory and mandatory checks only after the closure proof. |
| Reported invariant | Failure with the observed qualified name and chronological length. Use the checked occurrence to index the frozen request, verify its name and origin, and require the slot from the checked generated prefix and request mapping. Bind the trace digest to the observed tagged rows. Credit only that replay. |
| No accepted reply | Keep the actual child exit and public report when available. A reported failure stays unvalidated. Never guess a request by first matching name. |

Use [`accept`](../../spock/crates/spock_report/src/evidence.rs#L1110-L1161),
`VerificationReport::assemble` and [`strict`](../../spock/crates/spock_report/src/evidence.rs#L1758-L1799)
with `CertifiedScope::SourceModel` for accepted B3 evidence. An engine
exit of 0 or 12 can then yield strict 0 or 1 respectively. Keep a known
unavailable capability or unsupported scope, load failure and genuine
inconclusive search distinct at 15. Malformed or contradictory evidence,
missing required tools, failed audit, process failure and timeout yield
150. Neither exit carries a receipt. Use the engine-linked report path
throughout. Do not issue a finite-only report.

### Review gates

* **12**. One real execution for each unchanged model, capture alone.
  In a private test retain both parent records. Cross the complete
  packets in both directions, then substitute individual model, graph,
  binding, program, origin, options and result fields. Recompute envelope
  digests each time. Require rejection against the original record even
  if the substitute is internally consistent. Test a stale run of the
  same selection separately. No capture can produce strict 0 or 1.
* **16**. Through the installed CLI, show explicit refusal for any known
  missing semantic capability. Separately damage an expected checker,
  withhold its reply, change only the reply or kill the process. Verify
  the evidence failure and preserved engine tier when search ran.
* **24**. Require both actual positive outcomes and the [semantic
  controls](f0029-rust-evidence.md#outstanding-acceptance-cases) under
  matching test custody. Compare ordinary uncached Rust execution on
  the base and new build with identical inputs, toolchain and settings.
  Record exits, counters, timing and peak memory. Measure capture and
  full checking separately. Keep verification sequential and clean
  private output after each run.

## 16. Installed readiness

The [readiness recipe](../../formal/experimental/f0029/justfile)
`experimental-rust-search-readiness` takes the delivery directory and
a fresh absolute output path under `/private/tmp`. It generates `host.sh`
for execution outside just. The checkout must have the Git objects for
the [B1/B2 consumer](https://github.com/vrai-lang/vrai/tree/2214fe8807a6c36f5be8c324e68c65a8547c60df),
the [numeric family](https://github.com/vrai-lang/vrai/tree/14b5359816e0e69c4e06a11c91357fd952af8559)
and [#581](https://github.com/vrai-lang/vrai/tree/410e3dfee0046c8acf743ef3fde315e20a55596e).
The plan stages their sources, checks the import firewall and builds
239 generic modules and 58 shared checker dependencies sequentially with
the lane guard. It installs the
opt-in binary, runs capture controls and checks both selections through
the installed CLI. Keep the captures private and remove the output
directory after diagnosis.

The trusted builder must use fresh outputs from this guarded build.
The [stager](../../formal/experimental/f0029/rust_search_stage.py)
checks an independent digest of the source closure, its edges and the
unchanged concrete proof templates. The CLI embeds a digest of the
installation manifest at compile time. That manifest binds the checker,
compiled modules, proof inputs, interpreter, guard and stock Lean binary.
This assumes a trusted compiler, toolchain libraries and build environment.
File hashes and the runtime import audit cannot establish how an arbitrary
prebuilt module was compiled. The capture-only profile has no verifier
pin and cannot certify. Removing a required module from a sealed build
fails before search.

The [checker](../../formal/experimental/f0029/rust_search_check.py)
runs the guarded steps in sequence. It evaluates the complete consumer
on the staged bytes, checks the concrete row theorem and proves both
checker passes on the same input. Finally it requires the quoted pair's theorem
`F0029.RustSearch.Run.verified`, its exact type, the dependency audit,
the same result as the first process and the expected import closures.
Lean can evaluate later commands after an elaboration error. Intermediate
JSON has no authority. Only successful completion of every step can
write the claim and emit the acceptance marker. The parent requires the
reply digest from that process, checks the closed reply schema and
revalidates custody before source-tier report assembly.

### Observations at 9a73cff32

The clean generic build took 230.0 summed guard seconds with peak
1,168,654,336 bytes. On private Rust captures both executable checks
passed, including `checkLowering`, engine-linked scope and the independent
source verdict. The loaded import graphs matched. These are evaluation
results only.

| Selection | Engine exit | Executable proposal | Concrete kernel check |
| --- | --- | --- | --- |
| `one_proc` | 0 | Closure, 3 entries | Rejected |
| `two_procs` | 12 | `State::no_lost_update`, occurrence 0, slot 0, 5 chronological states | Rejected |

On both inputs the unchanged upstream `RustSearchVerify.lean` at line
15 gets stuck reducing `match inspect capture.fst with` in
`by decide +kernel`. The axiom audit rejects the resulting `sorryAx`.
The installed template produced the same error under direct guarded
checks. Neither input has a concrete proof. A failed verifier requires
strict 150, with the engine result preserved and no claim. The
[host check](../../formal/experimental/f0029/rust_search_readiness.py)
requires this exact refusal. Local nested process permissions prevented
the installed parent from acquiring the lane slot in the author sandbox.
The host check rejects that earlier failure. Positive acceptance and the
ordinary performance comparison remain open.

## 17–20. Independent refusal controls

The controls exercise three separate boundaries.

* `experimental-rust-search-negative` stages the reviewed sources without
  compiling them. It checks the independent pin over the proof inputs,
  both installed wrappers and the compiled import specification. It
  exercises both import audits and the guard and axiom diagnostic reader.
  A diagnostic fixture cannot issue a claim.
* `experimental-rust-evidence-accept` runs the Rust controls with real
  searches and no Lean build. These include an import that changes
  resolution with all previously read files intact, repeated requests
  with a shared declaration, a generated range check with unchanged
  trace, the other legal interleaving and individual missing trace rows.
  The parent compares the original ordered options, requests, tagged
  rows and staged bytes. A test-only child exercises the reply transport,
  including death after a success marker, a missing reply, a changed
  slot and resealed stale identities. Contradictory conclusions must
  fail against the engine before report assembly, even when the checker
  did not run. These tests supply no evidence of semantic acceptance.
* The sealed readiness gate repeats the Rust controls. It also runs the
  installed CLI on damaged copies. Replacing the proof with only imports
  must fail even after updating both the manifest and external seal.
  The independently embedded pin stays fixed. An extra compiled module
  or an indirect proof input must also fail before search. Once search
  has run, verification failure must preserve the raw engine answer,
  with strict exit 150 and no public claim.

The exact generated slot and source occurrence still require the checked
consumer. Rust checks agreement with the retained request and rules out
impossible offsets. A transport rejection cannot establish that the
consumer rejects a semantically wrong but internally consistent input.

## 21. Concrete row theorem

The installed verifier checks the upstream
[`RustSearchKernel.lean`](https://github.com/vrai-lang/vrai/blob/b577d6d5307708d9165f5bb936b211aa97da9e92/formal/experimental/f0029/RustSearchKernel.lean)
on the same private packet. The executable proposes a model. The kernel
establishes `Components` for that model, packet and result. This covers
the IR rows and lowering check, the finite certificate, the source verdict
and, for a violation, the named replay with the checked occurrence and
physical slot. The wrapper checks the type of `Kernel.checked`, audits
the axioms of that theorem and `Kernel.Components.establish`, checks the
loaded imports, rereads the input and compares the projected result
byte for byte with the first process's proposal.

`Components.establish` requires both production passes, accepted translation,
equality to the proposed model and alignment of the request inventory.
At checkpoint 21 the separately reviewed body sweep was a partial
result toward those premises. Its imports stayed outside the generic
consumer.
The final process still has to prove `Established` independently. The
readiness gate requires the row check to succeed before it accepts the
known production reduction error as a refusal. No intermediate result
can trigger a second search, a fallback or a claim.

## 22. Ordinary Rust and collection cost

The local `experimental-rust-search-perf` recipe takes the delivery
directory and a nonexistent absolute output path under `/private/tmp`.
Run it in a clean detached checkout. It checks out the pre-B3 baseline
`44a44b5c5` separately, compares the lockfile and input bytes, builds
one crate at a time with the guard and runs `experimental-rust-search-measure`.
The local run used the recipe's individual guarded commands on detached
checkouts of that baseline and `dc9abae8c` with Rust 1.97.1, debug profile.

Each of the three binaries ran each case 18 times after warmup, cycling
through all six orders three times. Each run had one worker and no
verdict cache. The baseline, ordinary B3 build and opt-in build with
capture idle returned identical JSON except for `seconds`, including
the witness, counters and seen-set implementation. The table gives
median wall milliseconds with median absolute deviation in parentheses.

| Model | Exit | Distinct / generated | Baseline | Ordinary B3 | Opt-in idle |
| --- | ---: | ---: | ---: | ---: | ---: |
| `one_proc` | 0 | 3 / 3 | 16.298 (0.381) | 16.756 (0.592) | 16.615 (0.477) |
| `two_procs` | 12 | 12 / 13 | 19.365 (0.618) | 19.776 (0.868) | 21.477 (0.788) |
| `three_keys` | 0 | 2,641 / 28,585 | 67.193 (2.501) | 66.820 (2.388) | 66.757 (1.309) |

The feature-off differences were +0.458, +0.411 and −0.373 ms. The
idle feature build took 2.112 ms longer than baseline on `two_procs`.
These local observations cannot establish performance equivalence or
replace the hosted paired performance gate.

The capture profile forces the #273 plain VM settings. In particular,
`two_procs` normally uses a packed seen set. The measurement checks
the plain report independently on each binary and compares capture
against that exact report. Six timed runs per mode alternated order.
Each capture preserved the engine exit and returned strict 15.

| Model | Plain median wall ms | Capture median wall ms | Capture median engine ms | Capture peak RSS bytes |
| --- | ---: | ---: | ---: | ---: |
| `one_proc` | 18.880 | 1,662.255 | 4.398 | 204,242,944 |
| `two_procs` | 17.668 | 1,483.837 | 3.944 | 204,423,168 |

Wall time includes process startup, input and tool hashing, graph
export and all custody checks. Peak RSS is the maximum reported by
`wait4` for the invoked CLI across those runs, without summing child
processes. These capture measurements exclude Lean. On fresh sealed
captures the direct guarded row theorem took 2.422 s and 2.769 s
respectively, with peaks of 1,520,254,976 and 1,648,607,232 bytes.
The full production proof still refused both captures.

## 23. Production checker and translation readers

At `2214fe880` the upstream proof reaches both production checker
passes. The installer pins the additional dependency graph, sources
and compilation order. It builds the 58 shared dependencies once and
compiles 16 modules, including the previously described row theorem,
in a fresh private directory per capture. The family modules come from
`14b535981`. The instance proof uses the upstream mapping from
`InstanceProgram.lean` to `InstanceDerivation`.

The finite reader receives a projection of the packet's graph and model.
`Kernel.sameInput` checks their equality to the quoted packet, including
the entry path. `Kernel.accepted` proves success of the actual
`Surface.Check.checkModel` in both modes. `Kernel.readyForTranslation`
retains the recording state and `Kernel.requestRead` checks the reader.
The installed wrapper reasserts the checker type and compares the
projected result and packet bytes again. Only this step admits the
additional imports. The final theorem still uses the original generic
import inventory.

These statements concern the actual `lost_update.spock` entry in the
packet. They do not rename it to the separate #581 fixture at
`specs/lost_update.spock`. Full translation, discipline, equality to
the candidate and exact request alignment still have to be established
before a claim can be issued.

## 24. Installed source verdicts

The experimental driver now consumes the
[full proof at 50917b9b7](https://github.com/vrai-lang/vrai/tree/50917b9b76309db8c2218729ea8978911080aca8/formal/experimental/f0029).
After the two checker passes, four more modules establish the production
inputs, action and invariant translation, complete model and request
alignment. The verifier checks the source closure against the upstream
proof inventory and the compiled imports against the pinned edges. The
last process rereads the private packet and must prove
`Run.verified : Established capture.1 capture.2`. It checks equality to
the packet and result used by `Kernel.established`. The wrapper
compares this result to the proposal and checks the input bytes again
before writing a claim. Partial imports or endpoint audits cannot issue.

`experimental-rust-search-readiness` prepares the host script in an
absent private output directory. Run that script outside just. It builds
the shared modules, seals a new installation, runs the custody and
installation controls and launches two fresh strict checks. The gate
requires source-model evidence tied to the checker seal, invocation,
selection and packet digest, with these outcomes.

| Selection | Observed engine exit | Required strict exit | Checked result |
| --- | ---: | ---: | --- |
| `one_proc` | 0 | 0 | Closure of three states |
| `two_procs` | 12 | 1 | Five-state replay of `State::no_lost_update`, occurrence 0, slot 0 |

Both examples have one named invariant and no generated predicate.
They do not establish coverage of duplicate requests or nonzero
generated offsets. The checker and Rust custody checks remain required
on each invocation. The unsealed capture-only build still withholds
certification.
