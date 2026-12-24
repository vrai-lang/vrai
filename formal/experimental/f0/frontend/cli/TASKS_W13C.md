# Handlers, assumptions, generic functions and floats from the CLI to the release

Experimental and unsigned. Wave 13C connects four lanes to the binary, the CLI and the audit:
[handlers](../v11/TASKS_HANDLE.md) (13H), [models without states](../v11/TASKS_ASSUME.md) (13A, 14A),
[generic functions](../v11/TASKS_GENERIC.md) (13G) and [IEEE 754](../v11/TASKS_FLOAT.md) (13F).

## What a result says

| Source | Statement | In the result |
| --- | --- | --- |
| ordinary | the three of Wave 12, unchanged | unchanged |
| the model binds effects | `LanguageStatementV11.Claim`, `.handled` | `handlers`: each effect, handler and position |
| generic functions or closures | `LanguageStatementV11.Claim`, `.generic` | `generics`: each copy with its types, and what is `idle` |
| only constants, types and `assumptions` | `AssumeStatementV11.Claim` | `assumptions-checked` or `assumptions-refuted`, without scope, states or engine |

- The claim is about the graph as it is written. The proof is about a normal form, and the theorem says that this is the
  normal form of that source. Settings keep their positions in the source.
- `AssumeStatementV11` is apart from the others. No assumption result says that a model is safe, and none has a start.
- Step properties of a handled or generic model are an omission. A handled model with `refines` is refused, and a generic
  one leaves every request open.
- Floats have no form of their own. They are values of every statement.

## The path

1. **Assumptions first.** `source_certificate.rs` looks at `assumptions_only` before it admits or hunts anything. A false
   or undefined assumption is an answer there and not a refusal. If Lean says anything else, the result is withheld.
2. **A narrow feature.** `experimental-generic-functions` allows generic functions and nothing else. A test in
   `spock_types` has match guards in actions, predicate patterns and struct lets refused with only this feature on. By
   default generic functions are refused too. `experimental-upstream` includes it and stays off.
3. **Floats by their bits.** A trace and a state set have `[width, bits]`. Lean reads it at the declared type and
   refuses another width, a NaN that is not the canonical one, a number and a string. `spock check --json` is unchanged.
   The state set is now a list of `spock_ir::Value`, because the engine's node table takes no float.
4. **Kernel.** `V11Core` calculates with `Ieee`, on whole numbers. `==` and `!=` of two floats are the standard's, any other
   equality compares bits, and unary `-` flips the sign. `budgetSet`, the fuel and the cap of 2,000 states are as they were.
5. **Release** reads the bindings, the copies or the assumptions from the source again and restates the claim.
   No proof may import `V11HandleSearch`, `V11AssumeSearch`, `V11AssumeHint`, `V11SpecializeSearch` or `V11FloatWire`.

## The 20 rows

From `just corpus-some` with four workers. The ordinary check by the same binary agrees with all 16 conclusions. All were
unverified before. [corpus.tsv](corpus.tsv) and [the ledger](../ledger/README.md) are not updated here, because
`ledger/merge.py check` wants both to say the same. That is left to the integration onto `origin/main`, after #668 lands.

| Model | Result | |
| --- | --- | --- |
| `init_order::m`, `two_counters::m`, `keyed_log::mem`, `keyed_log::tail` | verified-full | |
| `token_ring::{bag,fifo,lossy}` | unverified | effects in several files |
| `token_ring::live` | unverified | modules: unsupported declaration |
| `generic_pipeline::calibrated_batch` | verified-full | one copy, `map_seq<Int, Int>` |
| `generic_pipeline::unclipped_gain` | refuted | slot 0, 4 states, the last `[4, 8, 12]`; `expect@4` is listed as omitted |
| `fp_drift_vs_rational::exact_rational_sum` | verified-full | |
| `fp_drift_vs_rational::f32_accumulation_drift` | refuted | slot 0, 11 states (step 10), the last sum `0x3F800001`; `expect@4` omitted |
| `fp_drift_vs_rational::f16_overflow_nan` | refuted | slot 0, 13 states (step 12), the last gain `0x7C00`; `expect@4` omitted |
| `car_talk_puzzle::model_1`, `simple_math::seven_values`, `sums_even::mc` | assumptions-checked | 3 to 5 s |
| `stones::forty_pounds` | assumptions-checked | 65 s |
| `car_talk_puzzle::model_2` | assumptions-checked | 281 s |
| `transitive_closure::up_to_three` | assumptions-checked | 466 s |
| `reachability_test::all_graphs` | assumptions-checked | 535 s |

The refuted rows need `--experimental-allow-projection` because of `expect`. Without it they are unverified. The other 274
models were not run.

## Checks

| Check | Result |
| --- | --- |
| `v11/pins.py`, `test_pins.py` | 33/33 inputs with `SemFrame` and `SemEval`, 2/2 signed inventories; 2 tests |
| `f0` `just cache-test` | 6 of 6 |
| `cargo test … --bin spock source_certificate` | 26 pass, with `experimental-source-certificate` alone and with the generic feature |
| `spock_types` tests; `spock_engine` state sets | pass by default, with the narrow feature and with `experimental-upstream`; 7 pass |
| `cargo clippy -p spock-cli -p spock_types --no-deps --all-targets -- -D warnings` | clean, also with both features |
| `cli/exercise.py` | every group passes |
| `v11/controls.py`, `v11/edges.py`, `v11/p1.py` | 514 of 514; 295 agree with the engine and 19 have no v1.1 verdict; the five lists match |
| Controls of the lanes | handlers 574, assumptions 738, generics 541, refinements 357, floats 194, all pass |
| Controls of `v11_cert` and `v11_sym` | 127 variants refused and 48 originals accepted; 227 pass. No file of `v11_sym` changed |

The new groups in `exercise.py` break what this wave adds: another handler or closure, forged claims and packets, a proof
moved to another job, and wrong answers of the engine. For floats that is another bit, another width, another NaN, a lost
`-0.0`, and numbers or strings in place of bits. The reader drops each. A certificate with one other bit
gets past the reader and fails in the kernel. `v11/controls/float/meaning.spock` has `inf - inf` as NaN.

## What to know in a review

- `V11Core.within` takes any whole number for a float, because the soundness proof of `v11_sym` needs that. It does not let a
  wrong value in. States are only what the kernel evaluated, and every float operation checks width and bits and
  has a gap for anything else.
- `V11Core.floatArith` is left without a rule. `v11_sym/SymHint.lean` names it, so symbolic proofs about floats stay refused.
- The lists `statement_v11/p1*.json` grew by the five float modules that `V11Core` and `V11Elab` import. So did the lists
  of allowed modules in the controls of four lanes.
- In `exercise.py` the audit now counts three forbidden imports below a proof that imports `V11Hint`, not two, because
  `V11Witness` reads floats with `V11FloatWire`. The proof is refused as before.

## What stays open

- `token_ring`: effects in several files, and a module that is a declaration.
- Quotients, conversions, `sqrt` and other float methods, and floats in a set or a key.
- Step properties of handled and generic models, and refinements of handled ones.
- The rows of `corpus.tsv` and `ledger/coverage.tsv` for the 20 models above, at the integration.
- A sweep of all 294 models. The counts in [README.md](README.md#measured-results) are from before this wave.
