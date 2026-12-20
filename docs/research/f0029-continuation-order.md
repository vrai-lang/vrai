# Experimental F0029 continuation-order containment

[#608](https://github.com/vrai-lang/vrai/issues/608) suspends certification of
programs containing an action bind. This applies to closures and named replays.
It does not change which states the Rust engine explores.

## CP1–3. Executed packet

In the [shared condition](../../spock/crates/spock/src/certified_strict/order.rs)
every action in the executed program must be free of `Step::Bind`, including
inside a branch, an initializer, a helper or a continuation. An identity return
still forwards a result to the engine. No exception depends on a model name,
a provider, reachability, a previous proof or a claim about a handler.
This conservatively suspends new B3 receipts for Lost Update, tcommit and
both read-back handlers. B0 actions construct the record directly.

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

The `b3-order` recipe in [b3.just](../../formal/experimental/f0029/b3.just)
exercises a capture-only installation. `b3-order-guarded` adds custody tests
and B0 fixtures from the independent B0 branch. The base CLI returned only
a generic capture-only message on both polarities. The test compares ordinary
and observed engine reports apart from elapsed time, checks the digest against
a separate VM execution and requires distinct packet identities across repeats.

## Observation ledger

* Measured on Rust with one VM worker, the branching continuation returns a
  three-state closure or a `Counter::stationary` violation depending on the
  request. The identity-return reproducer reports `S::positive` (12).
  The caller-fault reproducer reports division by zero (150). The latter is
  outside B3's closure and named-invariant packet types. The two reproducers
  are from the nested-call comparison at `ed1995033`.
* Predicted from `SpockIR.stepD` in `Eval.lean`, evaluating the entire
  callee before its continuation encounters the later overflow first on
  those two reproducers.
* Confirmed Rust/Lean disagreements are pending OPS-29. This gate establishes
  a syntactic exclusion only. It does not establish order agreement on the
  remainder of the language.
