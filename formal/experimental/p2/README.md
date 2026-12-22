# F0029 experimental expression checkpoint for #602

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

The ops-tail test isolates the IR change in memory on a fresh lowering.
Keep it as a negative control. Do not ship plain inlining. A future
design must preserve the helper identity and call span at each arm,
for example through a reviewed terminal action invocation with no
continuation. That changes the shared IR and needs separate agreement.
Both parent Local::load and child suite::load converge at load_parsed.
Any new representation must reach both before execution, survive IR
validation and metadata recomputation, and agree with the actual compiler
input emitted in spock_engine/src/search.rs. Never substitute a checker-only
program. Retain every existing Bind refusal for both outcomes.

## Guarded Ops packet

Use a clean private checkout of this commit. Run the following recipes
from this directory. Record the head, tool hashes, exit statuses, logs,
elapsed times and guard peaks. No publishing or activation.

| Recipe | Inputs and acceptance |
|---|---|
| `just preflight EXPORTER` | Existing absolute surface_ast_dump path. Verify source, export digest and import order. No build. |
| `just ops-tail CARGO_GUARD` | Fleet cargo_guard.py absolute path, one targeted spock_engine test. Require both validations, the original two binds, candidate zero binds, the four-state cycle and changed action IDs. |
| `just ops-lean EXPORTER LIB LANE LEAN` | Absolute paths to inventory exporter, verified CP4 419-object library, fleet lane_lean.py and stock Lean 4.37.0 binary. Require four successful guarded modules, no warnings and only standard axioms for compile and original_admission. |

Stop on a pin mismatch or first failed module. Retain diagnostics.
The two guarded jobs are independent. A successful packet still needs
independent review before CP1 acceptance. CP2 must integrate the reader
into action updates, predicate construction and aggregate cost proofs.
