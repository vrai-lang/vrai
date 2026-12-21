# Experimental F0029 continuation-order containment

[#608](https://github.com/vrai-lang/vrai/issues/608) suspends certification of
programs containing an action bind. This applies to closures, named replays and mandatory deadlock replays.
It does not change which states the Rust engine explores.

## CP1–3. Executed packet

In the [shared condition](../../spock/crates/spock/src/certified_strict/order.rs)
every action in the executed program must be free of `Step::Bind`, including
inside a branch, an initializer, a helper or a continuation. An identity return
still forwards a result to the engine. No exception depends on a model name,
a provider, reachability, a previous proof or a claim about a handler.
This conservatively suspends new B3 receipts for Lost Update, tcommit, the handshake
and both read-back handlers. B0 actions construct the record directly.

B3 requires the child's VM input, the loaded IR and independent parent lowering
to agree. It checks derived total actions separately. `order.ir_sha256` hashes
the execution event's `program` as sorted compact ASCII JSON, using the
collector's canonical encoding. `order.packet_sha256` hashes the exact staged
bytes including the run nonce and process capture. The same bytes are checked
against the retained observation. A mismatch is an evidence failure. The
CLI tests eligibility before dispatch and again on the answer's receipt digest
before acceptance. Unsupported runs retain the engine report and return
`incomplete` (15), `order.status = unsupported`,
`reason = nested_action_continuation`, no claim and null evidence.
Eligibility alone establishes no verification result.

## Enabled through a bind (F0014)

The separate `--certificate` path inspects the search's compiler input
before constructing the certificate. It checks every action expression and follows
function calls from those expressions. If an `Enabled` target contains a
`Bind`, a successful search returns 22 before opening the certificate file.
Generated refinement predicates already use synthetic bind wrappers.
Applying the B3 blanket exclusion to this writer would suppress ordinary
refinement files too. This check makes no general claim about fairness,
guard coverage or other consumers of enabledness.

For the same guard with a single refinement and its generated initial and
step checks, B3 can capture a refusal even without a named invariant.
It checks the request sites and exporter inventory. The parent independently
lowers the initial-state property and compares both the original and the
executed IR in full. The packet binds the latter, including the added predicate.
Refinement packets cannot reach a verifier. The `b3-order` regression requires
an ordinary success, no legacy file and two fresh strict refusals with the
independently observed IR digest.

The `b3-order` recipe in [b3.just](../../formal/experimental/f0029/b3.just)
exercises a capture-only installation. `b3-order-guarded` adds custody tests
and B0 fixtures from the independent B0 branch. The base CLI returned only
a generic capture-only message on both polarities. The test compares ordinary
and observed engine reports apart from elapsed time, checks the digest against
a separate VM execution and requires distinct packet identities across repeats.

## CP4–6. Other providers and the installed boundary

The legacy collector requires the compiler input and loaded program to
match, then includes the VM event's IR digest and the typed Rust decision
in its existing packet digest. A blocked non-strict run keeps the engine
exit and reports `uncertified: unsupported` without evidence. The legacy
strict parent independently derives both fields from its lowering and the
packet. It reports unsupported requests and exits 15 without running a
checker. The [standalone Lean checker](../../formal/experimental/certified/CertifiedRun/Driver.lean)
also traverses the decoded actions, irrespective of an annotation in the
packet. Both Rust and Lean reject a bind in any branch.

The B3 verifier reads the same eligibility decision from Lean on its
private packet, checks that the bytes did not change and requires eligibility
before running the issuance proof. The CLI will reject even a matching
positive provider reply for a blocked packet. The separate CI proof
regression retains the previous `Run.verified` and `ReceiptFor` statements
on Lost Update, tcommit and the handshake and never writes a claim. No exception comes from the proof
or from the old effects admission snapshot.

`b3-order-accept` in [b3.just](../../formal/experimental/f0029/b3.just)
adds a fresh guarded installation, damage controls, a legacy checker
that would accept every input if contacted, and a Rust/Lean eligibility
comparison on executed programs. Two more captures carry a false
continuation flag and recomputed packet digests. The standalone checker
must still refuse them. The independent inputs are the B0 pair
at `07ae57dfc` and `write_read.spock` at `d7835e706`. The B0 pair passes
the order condition on both polarities. Its translation and endpoint
proofs remain with the B0 owner. Integrations must retain the check
before provider selection and again at acceptance, and recompute the
source pin on the combined sources.

## Observation ledger

* Measured on Rust with one VM worker, the branching continuation returns a
  three-state closure or a `Counter::stationary` violation depending on the
  request. The identity-return reproducer reports `S::positive` (12).
  The caller-fault reproducer reports division by zero (150). The latter is
  outside B3's closure and named-invariant packet types. The two reproducers
  are from the nested-call comparison at `ed1995033`.
* The observed Rust covers have 3 states for `one_proc`, 34 for `three_rms`
  and 13 for `tail`. The `two_procs` trace has five states and names
  `State::no_lost_update`. The `zero` trace has two and names
  `State::read_back`. All five programs contain binds. The B0 controls
  give a two-state cover and a two-state `Lamps::daylight` trace.
* Predicted from `SpockIR.stepD` in `Eval.lean`, evaluating the entire
  callee before its continuation encounters the later overflow first on
  those two reproducers.
* Confirmed Rust/Lean disagreements are pending OPS-29. This gate establishes
  a syntactic exclusion only. It does not establish order agreement on the
  remainder of the language.
