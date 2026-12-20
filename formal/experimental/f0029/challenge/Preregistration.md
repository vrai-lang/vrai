# Two-author sealed challenge, #576 round two

This is a new round. The original blind failure stands. The coordinator
publishes the reviewed revision and both manifest fingerprints on #576
before commissioning independent authors. Only the [author sheet](AuthorGuide.md)
and assigned letter go to each author. Neither author gets the survey,
the other submission, tools, repository, fixtures or feedback. The harness
owner receives no submission. No development rehearsal counts as a trial.

## Grammar and survey

The sheet defines the admitted syntax and protocol requirements for both
files. The [108-row inventory](GrammarResults.tsv) identifies each probe
by name, syntax boundary and source SHA-256. It preserves exit status and
the first reading alongside the validated outcome. The coordinator retains
the original files and unabridged reports. The `grammar-check` recipe takes
that results directory and compares the offline reading to the table.
The table identifies the failing phase when reported. It does not attribute
an internal verifier error to the model's semantics.

| Installed outcome | Count | Consequence for this round |
|---|---:|---|
| Production certificate | 6 | Reference, singleton replacement, explicit set copy, set of tags, duplicate occurrence and explicit true policy. |
| Structural certificate | 1 | A bounded integer column generates a check. Exclude it from the production round. |
| Unsupported | 66 | Includes alternate frame layouts, additional declarations, payload enums, nonuniform initialization, compound move bodies, unsupported expressions and deadlock off. |
| Inconclusive | 5 | False initialization, blocked progress and broken preservation are proof controls. Exclude nested and multiple binders after open step obligations. |
| Evidence failure | 30 | Exclude these forms. They include naming an anchor atom, deeply nested syntax, alternate dispatch shapes, nonempty initial sets, direct inequality, existential tests, comparisons between fields, complex set operations and omitted invariant lists. |

The six successes are small probes, not six qualifying protocols. The
sheet restricts the round further to actor sets, two anchor actors,
at least two dispatch alternatives, and a distinct property and strengthening.
Duplicate requests cannot serve as a strengthening. Single-binder universal
tests may occur in separate subexpressions. No progress or proof-search
guarantee follows just from using this syntax.

The first survey reader reported 65 unsupported and one unvalidated.
The path of the `spec` probe was `spec/source/spec.spock`. Rust's
`certified_strict::Selection::of` uses the nearest `spec` directory as root,
so its entry was `source/spec.spock`. The probe harness expected only
`spec.spock`. Reconstructing the relative entry from the original path
and the graph digest from that entry, source and empty edge list validates
the retained exit 15 refusal for the model frame. No case was rerun.
The trial rejects a mismatched entry before it spends the capture directory.

The [export assessment](Scoring.md) covers #597. Both files must lower as
one standalone model without interfaces, effects or imports. Graph and
settings digests refer to the same canonical inputs. Do not compare receipt
digests between invocations.

## Fixed installation and limits

Use the accepted experimental production installation at driver
`51f760bf4a45f6a8c1cb14b837f3289120eb0420`, with synthesis from
`60b8c60a1c5709f8e73b012c85ee3cd5c0345c36`. The manifest binds the
installation path and files, proof templates, objects, generator, scorer,
grammar, survey, toolchain, Python, guards and command shapes. The
installation tool identity must match the accepted production pair.
Use the pinned Python 3.14.7 and Lean 4.37.0. No rebuild, manual proof,
strategy override, template adjustment or fallback is permitted.

Run serially. The disk floor is 14 GiB before each CLI invocation.
The CLI requests one thread and 16,384 MiB. Each guarded Lean leaf has
900 CPU seconds and 1,080 wall seconds. There is no added aggregate
wall timeout on the family invocation. The family has no finite state
cap. The anchor uses the default 1,024-state finite cap. The installed
automatic retry policy has a 120-second window with a 60-second verification
reserve. A second strategy attempt cannot satisfy this round. Record wall
time, peak memory, limits, attempt history and any failure for each run.

## Commands and sequence

Use the challenge justfile from the clean reviewed checkout. Every path
argument is absolute. The coordinator records the two manifest paths
and SHA-256 values from a single `freeze-round` on the production installation.
The slot directories are A and B. Each contains `manifest.json` and reserves
one adjacent `challenge576-first` directory. Moving the manifest to another
directory invalidates it. The following recipe invocations show the argument
order for each slot. Use its independently retained digests.

```sh
just --justfile formal/experimental/f0029/challenge/justfile verify "$manifest" "$fingerprint"
just --justfile formal/experimental/f0029/challenge/justfile trial "$manifest" "$fingerprint" "$model" "$carrier" "$safe" "$safe_sha" "$mutant" "$mutant_sha"
just --justfile formal/experimental/f0029/challenge/justfile score "$manifest" "$fingerprint" "$capture_sha" "$fresh_output"
```

Verify both slots before starting. Seal both submissions before the first
trial. Use canonical read-only originals outside directories named `spec`.
Capture A then B, each safe first and mutant second. Preserve each first
result, including a refusal. Score after both captures. The trial invokes
the ordinary experimental CLI with automatic selection and only adds
`--family` for the safe file. No explanation is passed to the CLI.

## First-run custody

The coordinator alone holds both submissions. Before disclosure or execution,
retain the original safe source, mutant and explanation digests for each
author independently of the files. Bind each one-shot capture directory
to its own reviewed manifest in a separate private directory. Record the
manifest fingerprints independently before running either trial.

For each author, retain the first-run capture SHA-256 **from the live trial
output** in the coordinator's independent record before scoring or transferring
the bundle. Supply this recorded digest to the scorer. Never substitute a
digest from the bundle or a later recomputation. A replacement bundle with
recomputed receipt and capture hashes can be internally consistent. Missing
or mismatched independent evidence precludes a pass. Preserve failed and
interrupted first results without a retry.

## Acceptance

For each letter require all of the following.

1. Independent review confirms the exact sheet grammar, independent
   authorship and a novel protocol. A must have two reachable anchor states
   with nonempty disjoint sets of enabled actors. Check all alternatives
   including global and stuttering moves on both paths. B must be structurally
   different and demonstrate a reachable singleton insertion, a consequential
   membership guard and quantified reasoning relating the set to other state.
   The generic certificate alone does not establish these distinctions.
2. The safe file exits 0 with a single automatic parametric attempt, deadlock
   enabled, ordered user requests and all four [dimensions](Scoring.md)
   established. Require production backing and both audited endpoints,
   covering the literal anchor and every positive carrier size.
3. The mutant differs by one minimal local move edit. Require exit 1, one
   automatic finite attempt at the same anchor and a checked replay reaching
   a changed state with a user invariant violation. Match the sealed
   qualified predicate, occurrence and slot. Review the predicted path and
   recorded replay against the original sources. Actor renaming by symmetry
   or another path to the same predicted violation is allowed. A different
   failed predicate, fault, deadlock or missing certificate cannot substitute.

Report the letters separately. The round passes only if both pass. Preserve
unsupported, inconclusive, evidence and infrastructure failures as distinct
observations. No diagnosis, repair or later rerun changes the first result.

## Development rehearsal

From a clean checkout, `scorer-test` in the challenge justfile takes the
accepted drivers and paired-results directories. It exercises `freeze`,
`verify` and `score` on the production installation with retained public
barrier and mutant records. Only the outer development capture is assembled
anew, in a temporary directory. It checks both reconstructed packets byte
for byte and rejects a relocated manifest and a wrong capture seal.

The manifest hashes installed objects and source files separately. It maps
the certified-run and Certificate273 libraries to their project directories.
The #577 statement audit comes from `15262f66e`. The shared module cache
also includes `FamilyGuardOutcomes`, whose last source before removal is
available at `71d889896`. Both historical source keys include the full Git
revision and their contents must match the pinned SHA-256. This inventory
records binary identity and source references without claiming a rebuild.
