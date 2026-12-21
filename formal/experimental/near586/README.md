# #586 experimental named-spec resolution

This is a diagnostic for the F0029 Rust search consumer. It issues no
receipts. The source classifier, the installed driver, the #608 order
check and the set of certifiable inputs are unchanged.

## What is established

For one file, one non-inherited model and a unique local spec, the new
reader accepts atom domains, a spec reference, and the existing restricted
invariant and deadlock tail. The spec must contain exactly init and next,
in that order, each a two-part reference. Nothing expands the source
graph. The independently resolved actions come from the spec, while the
model supplies the list position, expressions and policy.

* `NamedFrame.lean` proves reconstruction of both lists of entries, the
  target declaration's identity and membership, equality with Scope's
  written invariant occurrences, and positional lookup of the resolved
  terms. The last result uses the existing Machine resolver. A lookup
  proof does not establish a typed source execution.
* `NamedProbe.lean` compares these readings with recorded production
  resolution, physical slots, the VM program and F0020 lowering. For
  ordinary two-file frames the same comparison uses the existing
  independent reader. Generated bounds are collected from the state
  owner found through the spec. Scope's original inventory searches for
  an inline init, so the experiment checks the derived slot offset
  against Machine and the production predicates separately.
* The comparison runs as compiled diagnostics. It proves neither
  `Scope.Bound` nor `Run.verified`. Fresh strict runs and the Lean
  traversal must agree on #608. No provider is installed in the test CLI.

## Fixtures and outcomes

The current #586 snapshot is `f43eaed74`. The two spec files are pinned
including the imported voucher life cycle. The checks use the actual
`#273 execution` event and compare its digest with two strict runs per
selection. Both exits must be 15 with null evidence and no claim.

| Selection | Rust states | Written invariant entry | Physical slots | #608 |
|---|---:|---:|---|---|
| three_vouchers | 64 | 2 | 0 | blocked |
| transfer | 4197 | 9 | 0, 1 | blocked |
| redeem | 4199 | 9 | 0, 1 | blocked |
| cancel | 4199 | 9 | 0, 1 | blocked |
| paired (local control) | 3 | 1 | 1, 2, 3 | eligible |

In three_vouchers, the spec use occupies exactly one entry. The invariant
expression occupies bytes [2313, 2330) and the declaration [1803, 2096).
The paired control has two specs, a generated range check at slot 0 and
two occurrences of the same predicate with distinct written spans. An
existing spec with a different next action must fail against the recorded IR.
The gate checks fourteen malformed or mismatched cases.

## Recheck

Use the #608 capture-only tools (spock with experimental-rust-evidence
and surface_ast_dump from spock_types with experimental-certified-run)
and the corresponding B3 Lean modules. Keep the installed checker out
of the capture directory. The following steps use the near586 justfile.

1. Run `stage INSTALL OUT` with an absolute isolated capture directory
   and a fresh absolute output path. The recipe stages the gate importing
   both Lean modules and creates the cases from the checked-in fixtures.
2. From OUT, run the guarded Lean lane directly, sequentially compiling
   NamedFrame, NamedProbe and NearGate with OUT first on the Lean path,
   then the #608 B3 modules. Check the five axiom reports. The gate
   verifies the original frame refusal on the named inputs and the
   classifier refusal on every fixture before writing diagnostics.json.
3. Run `check OUT` to compare slots, source bytes, declarations and
   containment status against independent expectations.

For an eventual driver integration, a checked named frame would have to
feed the independent source derivation, generated checks, scope and
request binding, with proofs joining their readings to the verified
endpoint. Scope still refuses the [match in the life cycle invariant](../../../spock/specs/voucher_life_cycle.spock#L62)
and the [two set comprehensions in the commit action](../../../spock/specs/voucher_transaction.spock#L91-L92).
The voucher transactions also need import, alias, constant and forward-call
support in the relevant checks. All four real selections remain excluded
by #608 even if resolution succeeds.
