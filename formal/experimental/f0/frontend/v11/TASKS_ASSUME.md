# Assumptions without states: the interface of 13A and 14A

A model that has `assumptions` and no `spec`, `init` or `next` has no states. The state semantics refuses it and
keeps doing so: nothing of the earlier lanes changes. This lane reads such a model on its own and claims what
its list comes to. There is no scope, no trace and no safety in it, and it is never `Full`.

14A ([#662](https://github.com/vrai-lang/vrai/issues/662)) closed the last two of the seven models of the corpus. They ask for
sets of more than 4,096 elements, which the evaluator then refused to make. It has no such limit now, but the kernel would
need far too much memory to list them. What 14A added is a meaning for
ranges and `maps` of any size (`evalU`), a proof that it agrees with the evaluator, and rules that prove results
about it without listing the set.

| File | What it is |
| --- | --- |
| `V11AssumeEval.lean` | `evalU`, and its agreement with `eval`. Part of the statement. |
| `V11Assume.lean` | The reader, the outcomes, and what they mean. Part of the statement. |
| `../statement_v11/AssumeStatementV11.lean` | The claim. Its files are listed in `p1_assume.json`, unsigned. |
| `V11AssumeCert.lean` | Checks for the kernel with their soundness, and quantifiers in pieces. |
| `V11AssumeRules.lean` | The rules for ranges and for comprehensions over tables. No statement depends on it. |
| `V11AssumeQuote.lean` | `assume%`, which writes a context as a literal, and the parts of a quantifier or comprehension. |
| `V11AssumeSearch.lean` | Untrusted evaluation. No proof may import it. |
| `V11AssumeTargets.lean`, `V11AssumeParts.lean`, `V11AssumeBreaks.lean`, `V11AssumeWide.lean` | The seven corpus models. |
| `V11AssumeControls.lean`, `V11AssumeUnboundedControls.lean`, `controls/assume/` | The controls. |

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
- A set's `all` or `any` may take a named predicate or a function literal. Each element binds a fresh
  local inside any captured locals. The first decisive element stops evaluation, including before
  a later fault. For an inline predicate on `{x for x in s}` or `{x for x: T}`, traversal uses
  the original domain. Projections, filters and sequence conversions build the set first.
- Beside the list a model may have atoms, constants and `expect`. Anything else refuses it, before projection:
  `no states for KEY`. So does an empty or missing list: `no assumptions`.
- `expect` may be `ok`, `deadlock`, `invariant`, `assumption` or `assumption(f)` for a listed `f`, as in Rust.
  Other forms refuse the model: `expect without states`.
- `readA_stateless`: where `readA` succeeds, `readC` does not. So no model has a claim on both sides.

## Outcomes

```lean
inductive AssumeOutcome | assumptionsChecked | assumptionFalse (index : Nat) | assumptionFault (index : Nat)
def AssumeA (g : Graph) (m : String) (out : AssumeOutcome) : Prop     -- what `eval` finds under its budgets
def AssumeU (g : Graph) (m : String) (out : AssumeOutcome) : Prop     -- what the source means, by `evalU`
theorem AssumeA.meant : AssumeA g m out → AssumeU g m out
```

| Outcome | Meaning |
| --- | --- |
| `assumptionsChecked` | There are some, and all are true. |
| `assumptionFalse i` | Those before `i` are true, and `i` is false. |
| `assumptionFault i` | Those before `i` are true, and `i` is undefined (Rust's `ErrorKind::Undefined`). |

- `assumeA_unique`, `assumeU_unique`: a model has at most one outcome.
- `AssumeContext.unverified`, `BeforeBy.unverified`: a gap after true entries leaves no outcome. What comes after the
  first failure is not evaluated, so a gap there is harmless.
- For `AssumeA`, fuel, more than 2^55 - 1 tables, the subsets of more than 54 elements and an unsupported form are gaps.
  For `AssumeU` a set of `maps` of any size is none, and everything else is as before. The subsets of 55 numbers are still a
  gap (`past_limit_unmeant`).
- `gives_loader`: on the same list, the state loader's own check of assumptions comes to the same.

## Ranges and tables of any size

`evalU` is `evalStep` and `runStep` of `V11Core` with two operators changed: `a..b` is all the numbers between its ends
(`mem_rangeAll`), and `maps` is all the tables in the order of `opMaps`. `evalU_eval`: **wherever `eval` has a value or
a fault, `evalU` has the same one.** So it fills gaps, and changes no result. It is a meaning and not a way to
compute. For a range the two are now the same operator. The proofs use these rules, which are theorems about it:

| Rule | What it proves |
| --- | --- |
| `evalU_all_range` | `all x in a..=z { b }` is `b` at `a`, `a + 1` and so on in order, faults and gaps included. |
| `all_range` | It is true, if `affineTrue` is. That evaluates `b` once, with `x` as the line `1 * x + 0`. |
| `all_range_fails x`, `all_range_faults x` | It stops at `x`: `b` is false or undefined there, and true before. |
| `evalU_collect_maps` | A comprehension over `maps(ks, vs)` is `sift`, faults and gaps included (`sift_gather`). |
| `collect_maps`, `sift_cons` | What it keeps, from pieces that each fix the first entries. |
| `collect_maps_fault`, `sift_fault`, `sift_later` | It is undefined, and at which table. |

- `affine` reads `+`, `-`, `*` by a constant, `%` of a number that is never negative by a constant that divides the
  slope, comparisons that come out the same for every `x`, `if` (so `&&` and `||`), `let` and calls. It checks overflow at
  both ends of the range. Anything else gives no answer, and then there is no proof.
- `sift` evaluates the filter at one table at a time, and never has the set of all tables. It does evaluate all of
  them, since each could be undefined.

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
- `claim_iff`: a claim is `AssumeU` and nothing more.
- `claim_evaluated`: it is the outcome that the evaluator finds, where that finds one.
- `claim` makes a claim from `AssumeA`, as before, and `claimU` from `AssumeU`.

## The corpus: 7 of 7 models, 20 occurrences

| Model | Occurrences | Result | How |
| --- | --- | --- | --- |
| `car_talk_puzzle::model_1` | 2.0 | `assumptionsChecked` (`AssumeTargets.car_claim`) | evaluated |
| `simple_math::seven_values` | 8.0 to 8.7 | `assumptionsChecked` (`math_claim`) | evaluated |
| `stones::forty_pounds` | 2.0, 2.1 | `assumptionsChecked` (`stones_claim`) | evaluated, in pieces |
| `transitive_closure::up_to_three` | 0.0, 0.1 | `assumptionsChecked` (`closure_claim`) | evaluated, in pieces |
| `reachability_test::all_graphs` | 1.0 to 1.3 | `assumptionsChecked` (`reachability_claim`) | evaluated, in pieces |
| `sums_even::mc` | 1.0, 1.1 | `assumptionsChecked` (`sums_claim`) | 1.1 by `all_range` |
| `car_talk_puzzle::model_2` | 2.0 | `assumptionsChecked` (`AssumeWide.car_claim`) | by `collect_maps`, in pieces |

The evaluator has a result for the last two as well, but the kernel cannot list 1,000,001 numbers or 50,625 tables in
reasonable memory. Until the set budget went, theorems said that there was none (`sums_silent`, `carWide_silent`). The
Rust engine finds all seven true, which is observed and no evidence.

- `sums_even::mc` ranges over 0 to 1000000, both included. `x + x` is at most 2000000, so it does not overflow.
- `car_talk_puzzle::model_2` filters 15^4 = 50625 tables. The filter is defined at every one of them and keeps the 27
  partitions of 15 into four pieces, the lightest first (`breaks_kept`, `breaks_exact`). `is_solution` is true of the 11
  that the source lists and false of the other 16, and undefined for none (`partitions_solved`). `weighed_balance` has
  two disjoint sets of pieces for each solution and each weight from 1 to 15, checked by `is_representation` of the
  source. With any other list than those 11 the comparison is false (`printed_exact`).

"In pieces" is about the size of a proof. Where the evaluator has a result, the domain is evaluated whole,
and the body is proved at every value (`Every.append`, `eval_all`, `eval_exists`). `wide.py` writes
these modules. The domain of `stones` takes about 7 GB, so that one module may use 12 GB. The others keep the
6 GB of `build.py`.

What makes a wrong result fail is in `V11AssumeUnboundedControls` and in PAST of `run.py`: a range without its last
number, a sum that overflows only there, a number that divides by zero, a false number before an undefined one and the
other way round, a table that is left out, a filter that is undefined at the first or the last table, a solution that
is dropped, forged or changed, and forged witnesses. For the changes of `car_talk_puzzle::model_2`, the kernel proves
the one that faults at the first table, and that no changed source reads as the old model. The other results are
those of the search and the engine.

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
   The search needs `meant` for a range or tables past the budget. It lists them, so give it a time limit.
4. Read with `readA graph model = .ok context := kernel_rfl%`, where `context` is `assume% "graph.json" "model"`.
5. Prove with `assumeA (ev := lines) read kernel_rfl%`. A `Line` is `⟨⟨position, index⟩, name, verdict⟩` with
   `.holds`, `.fails` or `.faults`, one for each entry up to the first failure. The kernel refuses lines in
   another order, at another place or with another verdict.
   Where one proof would take too long, combine entries with `checkedU`, `failsU` or `faultsU`, each by
   `AssumeContext.atU_of` from the rules above. `sums_checked` is the pattern for a range.
6. The claim is `AssumeStatementV11.claim read (kernel_rfl% : describes context assumptions omitted = true) proof`,
   or `claimU` for a proof of `AssumeU`.
7. Report these apart from state safety, with counts of their own. `assumptionsChecked` is not `Safe` and not `Full`.
   Say that `expect` is not covered.

At integration, add `AssumeStatementV11` and `p1_assume.json` to `LISTS` in `p1.py`, and `V11Refine`, `V11AssumeEval` and
`V11Assume` to the modules that `controls.py` allows for this statement. Until then `controls/assume` checks both.

## Where the engine differs

- It has no budget for sets. Here a range and `maps` have none either, and the subsets of more than 54 elements are a gap.
- It accepts `refines = []` in such a model. Here every `refines` refuses it.
- It accepts a handler `type` entry there. Here it refuses the model: `no states for a handler`.
- It accepts an entry like `State::holds`. Here an entry is a bare name, as in the state loader.
