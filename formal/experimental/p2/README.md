# F0029 experimental expression and terminal action checkpoints for #602

The consumer is the strict B1 source compiler. This overlay leaves the
419-object library, provider, selector and receipt contracts frozen.
It does not issue certificates.

* ScalarExtension reads receiver fields, checked literals and addition
  through the prefix-independent B1 rules. Remainder, conjunction and
  membership in two written integer literals compose over those operands.
  Both literals are charged even when equal. No general set carrier is
  added. The caller must still enforce aggregate B1 limits.
* ScalarPair relates source canonicalization to machine membership,
  including duplicates. ScalarCompile targets the existing Emitted
  contract with a related runtime seed. No completed whole-program
  classification, observed result or successful translation is a premise.
* ScalarControls quotes a fresh inventory export of the unchanged spec
  and extracts both update RHSs and the written predicate. It checks the
  expected types, ordered field references, individual bounds and frozen
  measurement refusal. Separate controls exercise malformed inputs,
  duplicate and reversed sets, depth exhaustion and short-circuit faults.
  Quotation trusts the exporter and decoder. The kernel checks the
  resulting data. This does not establish source loading or action calls.

## Tail calls and #608

The current IR in spock_types/src/lower.rs uses two Bind nodes under Any.
Each receives local zero and yields its result local unchanged. The VM
already recognizes this tail shape in spock_engine/src/compile.rs,
bind_action_ungated. It keeps a naming frame. Yield::Emit picks the
innermost naming frame. Plain body copying loses that frame even if all
declarations, local slots and expression spans survive.

An exploratory comparison used the existing release spock binary
(SHA256 22813da6d079f8f4ee26d0ea1da456b8d671d6f7b58e966fff6a5d3df0eaeb55).
The corpus file and a separate temporary source with the two helper
bodies substituted at their calls each gave 4 distinct, 5 generated,
depth 4 and no unchecked requests in one-worker exact uncached search.
Seed 1 over four steps gave the same cycle, but producer, consumer,
producer, consumer became four next labels. This binary emitted no
execution capture. The source comparison is diagnostic only.

## CP1 and CP2 review criteria

| ID | Required observation | Author evidence |
|---|---|---|
| P2-1 | The original two updates and predicate are admitted with checked scalar semantics. | ScalarControls and the generic ScalarCompile emission proof. |
| P2-2 | The four declarations retain their order. Each terminal self call resolves uniquely and pays for its complete expansion. | Terminal.admit retains the ordered layout and a proof of the aggregate bound. TerminalControls checks the pinned graph, both call and receiver spans, one initial state, and the checked machine choice of the two parameterless helper bodies. |
| P2-3 | The program supplied to the experimental VM has zero binds. Its four-state cycle, labels, source sites and first violation on a broken variant survive. | The terminal recipe compares original, expanded and serialized programs. Plain copying gives four next labels. Expanding with naming frames gives producer, consumer, producer, consumer. |
| P2-4 | Nonidentity continuations, residual binds, stale targets and mismatched sites fail closed. A disabled engine rejects terminal metadata. | Both Cargo configurations and the Lean resolution controls. |

The experimental Rust constructor accepts a root choice of direct self
calls with a single self slot per helper. The result retains the declaration
table and result-local spans. Construction and restored IR validation both limit the combined expanded
helper bodies to 65,536 step and expression nodes. Each arm holds the expanded body. Its ordered
invocation records the target and the call and receiver sites. The VM
compiles that arm with the target's naming frame. The default build
recognizes the metadata so it can refuse it. Ordinary programs omit it.

## CP3 execution and kernel boundary

| ID | Required observation | Evidence |
|---|---|---|
| P2-5 | A new search on the frozen source has four rows, two ordered terminal calls and no Bind anywhere. | The private Rust test first requires #608 refusal of the ordinary packet. With a fresh nonce it rechecks the parent lowering against both source copies. The child independently lowers before explicit uncached VM search. The strict observer compares loaded IR, compiler input including total actions, settings and report. Swapping calls or dropping a row fails staging. |
| P2-6 | The exact retained closure proves safety of the pinned graph and model. | Capture reads the original /1 bytes twice, including the sites erased by SpockIR. Crossing checks the ordinary source checker, CP2 admission, inventory and layout, the ordered helper bodies, continuation exclusion, IR closure, machine comparison and finite certificate, positional projection and source closure. The theorem original_safe names the original graph and mc. The count measures supplied rows. Closure proves containment. |
| P2-7 | Existing #608 refusals survive for safe and violating programs. | The original capture, CLI order matrix, legacy collector controls and standalone Lean refusals use the existing guards. The private kernel also rejects a shortened cover, duplicate rows and reversed invocation metadata. |

The capture feature is private. Only the test parent adds VRAI_P2_TERMINAL
to the cleared child environment. Both paths apply the transformation
after normal loading. This keeps the shared loader and ordinary strict
capture unchanged. A lowering refusal prevents the test parent from
submitting a packet. The installed checker never receives a P2 claim.

The trusted boundary includes the Rust observer, exporter, JSON decoders,
quotation and custody of the printed digest. The kernel proves facts about
the quoted program and the pinned source graph. It does not verify the Rust
binary or a general compiler simulation. The pinned B1 classifier, its
issuer and the public driver remain unchanged.

## Guarded Ops packet

Use a clean private checkout of this commit. Run the following recipes
from this directory. Record the head, tool hashes, exit statuses, logs,
elapsed times and guard peaks. No publishing or activation.

| Recipe | Inputs and acceptance |
|---|---|
| `just preflight EXPORTER` | Existing absolute surface_ast_dump path. Verify source, export digest and import order. No build. |
| `just ops-tail CARGO_GUARD` | Fleet cargo_guard.py absolute path, two default tests for plain inlining and disabled-engine refusal. |
| `just terminal CARGO_GUARD` | Same guard, five tests with experimental-terminal-actions enabled. |
| `just ops-lean EXPORTER LIB LANE LEAN` | Absolute paths to inventory exporter, verified CP4 419-object library, fleet lane_lean.py and stock Lean 4.37.0 binary. Require seven guarded modules including Capture, no warnings and only standard axioms for compile, original_admission, expand, original, loaded and expanded. |
| `just install CARGO_GUARD TARGET OUT` | Use the guard's absolute debug output directory and a fresh absolute scratch directory. Build the inventory exporter and capture-only CLI. |
| `just capture CARGO_GUARD OUT` | Require one passing test and retain the printed packet SHA256 independently. The test writes OUT/terminal. |
| `just cross EXPORTER LIB LANE LEAN OUT/terminal PACKET_SHA256` | Check the separately retained digest, source graph and identity. Require eight modules and only standard axioms for verified, verdict and original_safe. |
| `just strict-controls CARGO_GUARD OUT` | Run the strict search suite, including ignored installation tests, in OUT/controls. |
| `just order OUT` | Run the unchanged order suite with B0 and read-back fixtures from pinned commits. |
| `just legacy-controls CARGO_GUARD TARGET OUT` | Build the legacy CLI separately. Check both collectors and retain the original and forged packets. |
| `just order-lean MODULES LANE LEAN OUT` | After order and legacy-controls, use the separate foundation modules to rebuild the four CertifiedRun modules and run RustSearchOrderControls. |

Stop on a pin mismatch or first failed module. Retain diagnostics.
Run the Cargo configurations sequentially. CP3 review covers P2-5 through
P2-7 and their interaction with the CP2 terminal representation.
