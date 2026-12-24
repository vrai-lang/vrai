# Assumptions without states: the interface of 13A

A model that has `assumptions` and no `spec`, `init` or `next` has no states. The state semantics refuses it and
keeps doing so: nothing of the earlier lanes changes. This lane reads such a model on its own and claims what
its list comes to. There is no scope, no trace and no safety in it, and it is never `Full`.

| File | What it is |
| --- | --- |
| `V11Assume.lean` | The reader, the outcomes, and what they mean. Part of the statement. |
| `../statement_v11/AssumeStatementV11.lean` | The claim. Its files are listed in `p1_assume.json`, unsigned. |
| `V11AssumeCert.lean` | Checks for the kernel with their soundness, and quantifiers in pieces. |
| `V11AssumeQuote.lean` | `assume%`, which writes a context as a literal, and the parts of a quantifier. |
| `V11AssumeSearch.lean` | Untrusted evaluation. No proof may import it. |
| `V11AssumeTargets.lean`, `V11AssumeParts.lean`, `V11AssumeWide.lean` | The seven corpus models. |
| `V11AssumeControls.lean`, `controls/assume/` | The controls. |

```
cd controls/assume
just build BUILD LEAN
just controls BUILD OUT LEAN DUMP [SPOCK]
just wide BUILD OUT LEAN DUMP
just p1 BUILD
```

## Reading the source

```lean
structure Assumption where at_ : Occurrence; name : String; pred : Nat     -- pred is a place in prog.funcs
structure AssumeContext where prog : Prog; assumptions : List Assumption; expect : Option Nat
def readA (g : Graph) (m : String) : Except Refusal AssumeContext
```

- An `Occurrence` is the canonical position of the setting and the place in its list, from 0. An entry that is
  there twice is two assumptions (`readA_distinct`).
- `attachedA`: the names are those of the list, in its order, and each entry runs the body that its own
  declaration compiles to, in the one environment that the source gives.
- Beside the list a model may have atoms, constants and `expect`. Anything else refuses it, before projection:
  `no states for KEY`. So does an empty or missing list: `no assumptions`.
- `expect` may be `ok`, `deadlock`, `invariant`, `assumption` or `assumption(f)` for a listed `f`, as in Rust.
  Other forms refuse the model: `expect without states`.
- `readA_stateless`: where `readA` succeeds, `readC` does not. So no model has a claim on both sides.

## Outcomes

```lean
inductive AssumeOutcome | assumptionsChecked | assumptionFalse (index : Nat) | assumptionFault (index : Nat)
def AssumeA (g : Graph) (m : String) (out : AssumeOutcome) : Prop
```

| Outcome | Meaning |
| --- | --- |
| `assumptionsChecked` | There are some, and all are true. |
| `assumptionFalse i` | Those before `i` are true, and `i` is false. |
| `assumptionFault i` | Those before `i` are true, and `i` is undefined (Rust's `ErrorKind::Undefined`). |

- `assumeA_unique`: a model has at most one outcome.
- `AssumeContext.unverified`: a gap after true entries leaves no outcome. Fuel, a set past `budgetSet = 4096` and
  an unsupported form are gaps. What comes after the first failure is not evaluated, so a gap there is harmless.
- `gives_loader`: on the same list, the state loader's own check of assumptions comes to the same.

## The claim

```lean
def AssumeStatementV11.Claim (g m) (assumptions : List (Occurrence × String)) (omitted : List Setting)
  (out : AssumeOutcome) : Prop
```

- `assumptions` lists every entry, also those after a failure. `omitted` is `[("expect", position)]` or `[]`.
- `claim_fixed`: the lists and the outcome are functions of the source. `claim_some`: the list is not empty.
- `claim_source`, `claim_distinct`, `claim_index`, `claim_uncovered`: what the lists say.
- `claim_no_states`: such a model has no claim of `SourceStatementV11`, `StepStatementV11` or
  `RefineStatementV11`, whatever the scope, the route and the outcome.
- `claim_iff`: a claim is `AssumeA` and nothing more.

## The corpus: 7 models, 20 occurrences

| Model | Occurrences | Result |
| --- | --- | --- |
| `car_talk_puzzle::model_1` | 2.0 | `assumptionsChecked` (`car_claim`) |
| `simple_math::seven_values` | 8.0 to 8.7 | `assumptionsChecked` (`math_claim`) |
| `stones::forty_pounds` | 2.0, 2.1 | `assumptionsChecked` (`stones_claim`), in pieces |
| `transitive_closure::up_to_three` | 0.0, 0.1 | `assumptionsChecked` (`closure_claim`), in pieces |
| `reachability_test::all_graphs` | 1.0 to 1.3 | `assumptionsChecked` (`reachability_claim`), in pieces |
| `car_talk_puzzle::model_2` | 2.0 | none (`carWide_silent`): 2.0 asks for 15^4 = 50625 maps |
| `sums_even::mc` | 1.0, 1.1 | none (`sums_silent`): 1.0 is true, 1.1 ranges over 1000001 numbers |

The last two pass `budgetSet`. The engine finds both true, which is no evidence here. Credit needs a rule about
the source that does not list the set (a range or a product, one value at a time), with a proof that it agrees
with `eval`. That is a change of the semantics, since `eval` itself has a gap there. A larger budget or a sample
is no such rule.

"In pieces" is about the size of a proof, not about the budget: the domain is evaluated whole, under
`budgetSet`, and the body is proved at every value (`Every.append`, `eval_all`, `eval_exists`). `wide.py` writes
these modules. The domain of `stones` takes about 7 GB, so that one module may use 12 GB. The others keep the
6 GB of `build.py`.

## For 13C: certificates and the CLI

1. Dispatch on `model.assumptions_only` before `hunt()`, and before `source_certificate.rs::admit()` can take the
   model for an engine refusal.
2. Map the engine's result, with an empty trace, to the outcome that is asked of the kernel:

   | Rust | Lean |
   | --- | --- |
   | `Outcome::Ok` | `assumptionsChecked` |
   | `AssumptionViolated` | `assumptionFalse i` |
   | `ErrorKind::Undefined` in an assumption | `assumptionFault i` |

   Rust names the function and not the place. Take `i` from the search (`mainA`), since a name may be there twice.
   `ErrorKind::Limit` and every other error have no outcome. An undefined constant is also `Undefined` in Rust, and
   `readA` refuses it.
3. Withhold on a mismatch, a gap, exhausted fuel, memory or time.
4. Read with `readA graph model = .ok context := kernel_rfl%`, where `context` is `assume% "graph.json" "model"`.
5. Prove with `assumeA (ev := lines) read kernel_rfl%`. A `Line` is `⟨⟨position, index⟩, name, verdict⟩` with
   `.holds`, `.fails` or `.faults`, one for each entry up to the first failure. The kernel refuses lines in
   another order, at another place or with another verdict.
6. The claim is `AssumeStatementV11.claim read (kernel_rfl% : describes context assumptions omitted = true) proof`.
7. Report these apart from state safety, with counts of their own. `assumptionsChecked` is not `Safe` and not `Full`.
   Say that `expect` is not covered.

At integration, add `AssumeStatementV11` and `p1_assume.json` to `LISTS` in `p1.py`, and `V11Refine` and `V11Assume`
to the modules that `controls.py` allows for this statement. Until then `controls/assume` checks both.

## Where the engine differs

- It has no budget for sets. Here a set past `budgetSet` is a gap.
- It accepts `refines = []` in such a model. Here every `refines` refuses it.
- It accepts a handler `type` entry there. Here it refuses the model: `no states for a handler`.
- It accepts an entry like `State::holds`. Here an entry is a bare name, as in the state loader.
