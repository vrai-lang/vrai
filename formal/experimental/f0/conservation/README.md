# Experimental two-field conservation pilot (#557)

Run the parent justfile's `conservation out lane lean dump` recipe with
a fresh absolute directory under /private/tmp and absolute paths to the
delivery-v2 lane_lean.py, stock Lean 4.37.0 and spock_types ast_dump.
It first runs the scalar and field-boundary regressions. The new reader
is specific to the two-field fragment. The original scalar reader still
refuses multiple fields.

## What the proof covers

[ledger.spock](ledger.spock) inlines the two guarded actions from
[stock_ledger.spock](../../../../spock/examples/stock_ledger.spock).
The recipe substitutes literal stock values in the start and both requests,
then exports the instances and two mutations as Surface graphs. The model
has no constants, assumptions or inheritance. Deadlock checking is off,
as in the original. The intended consumer is an experimental certification
driver. This experiment stops at Lean proofs about decoded graphs. It does
not verify the parser, the unchanged example or an installed driver.

LedgerInput reads the loaded singleton start, two ordered Int fields,
two guarded writes and two requests. LedgerBridge checks the initial list,
deadlock policy, record construction, open source step and ordered predicate
equations by definitional equality. Both right-hand sides read the same
prestate. Both enabled arms contribute to the source run before successor
deduplication. A fault in either arm must be ruled out.

LedgerPilot supplies the total and two lower bounds separately. The candidate
includes signed 64-bit field bounds. LedgerDischarge normalizes the reader
result and uses omega for eight obligations per instance.

| Obligation | Count |
|---|---:|
| Initial candidate membership | 1 |
| Both field results fit signed 64-bit arithmetic in each enabled arm | 2 |
| Simultaneous preservation per defined arm | 2 |
| Requested sum fits signed 64-bit arithmetic | 1 |
| Candidate implies conservation and capacity | 2 |

LedgerProof uses F0.safe to derive source safety without enumerating states.
LedgerControls independently checks the following obstructions at stock 2.

* Lost credit changes cancellation to add zero. Cancellation breaks
  preservation. Replay reaches (2,0) → (1,1) → (1,0) and fails slot 0.
* Overflow adds INT64_MAX to held on cancellation. At (1,1) both predicates
  hold and reserve emits (0,2), but cancellation faults. Replay checks the
  step fault. Preservation on defined cancellations alone would miss it.
* Removing only the free lower bound leaves a closed candidate admitting
  (-1,3). It fails the capacity implication. The same graph is proved safe
  using both lower bounds.

## One cold run

Stock Lean 4.37.0, one worker, pressure level 1. All 28 modules passed.
Summed guard wall was 25.069 s for the full recipe's Lean processes,
including 6.058 s for the seven ledger modules. Peak process memory was
538.6 MiB. Parser export time is excluded.

The two positive commands took 433 ms (2) and 407 ms (1,000,000), with
eight obligations each. The smaller instance ran first. These observations
do not establish an asymptotic cost bound. Three deliberate applications
of the same tactic in scratch failed at cancel preservation, cancel
definedness and capacity respectively.

LedgerAudit checked seven roots, including the two source safety theorems
and all three controls. The 15 earlier audited roots and three field
boundary reports also showed only propext, Classical.choice and Quot.sound.
