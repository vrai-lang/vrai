# Working on Vrai

Refresh main and read the linked issues, open PRs and latest review comments. GitHub is the shared record across sessions. Summarize relevant decisions here in the repo without copying private conversations or credentials.

If `AGENTS.local.md` exists at the repository root, read it too. It holds local workflow notes and is never committed.

## Take a task

- To propose or critique direction (goals, milestones, what to build or park next, whether something is possible), follow [setting-direction](.agents/skills/setting-direction/SKILL.md).
- For a multi-session change, find or open one issue. Record the owner, branch, base SHA, scope and acceptance test. Check for overlap before editing. If GitHub is read-only, give Josh the handoff to post.
- Use a dedicated branch. Coordinate shared files with their current owner. Leave another contributor's branch to them unless invited.
- Merge main into a branch only when GitHub reports a conflict. Use `just merge-main`, resolve and stage any source conflicts, then rerun the same command if needed.
- Follow [When to review](docs/review/review-guide.md#when-to-review). Name the actual owner and any reviewer in the issue, especially when both use the same login.

## Verify and hand off

- Reviewers read the [review guide](docs/review/review-guide.md) before reviewing a Vrai PR. Agents also follow the [agent review rules](docs/review/agents.md).
- Keep Rust changes in spock/ and Lean changes in formal/. For semantic changes, identify the affected F-numbered design and add a regression case. Explain any disagreement between the two implementations.
- Test a new abstraction (a type, shape, combinator, generic lemma or builder) by adding a case it is meant to cover. The test passes if adding the case creates fewer new obligations than before and leaves existing proofs and code untouched. Preserving the old interface with wrappers during a migration does not exercise the abstraction. Treat line count and diff size as secondary evidence only.
- Put scripts and repeatable tool invocations a person or CI runs in a `justfile` recipe (repository root, or the subproject's own), not in loose shell snippets in docs. Docs and PRs name the recipe.
- Follow [build instructions](README.md#build). On a developer machine, do not run full test suites. Build and test only what the change affects, once, using partial builds where possible, and leave the full suite to the GitHub `Gate`. Run a full suite locally only when the change makes it necessary, and say why. This applies to baselines and reviewers too.
- For the full `formal/Pipeline` build (`Pipeline.Proofs.Big`, axiom audit, generated modules), push the branch as `codex/*` or `claude/*` and read the `lean-full` run, or dispatch `pipeline` for the differential checks too. Neither is part of the required `Gate` check. Record exact commands, counts, skips, failures and anything unrun. Distinguish Lean theorems, trusted assumptions and observed binary behavior.
- A PR that defers work on purpose (a skipped check, a parked feature, a cut scope) opens an issue labeled `shortcut` in the format below: what was skipped, why, the risk and what closes it. It links it from a "Shortcuts" section of the affected F-numbered design. Close the issue and drop the line when the work lands. "Limitations" stays reserved for Vrai's documented semantic scope.
- For changes to reviewed statements follow [REVIEW.md](REVIEW.md). Only a human reviewer signs a claim.
- Link the PR to the issue. On pause, leave the head SHA, evidence, blockers and next action there. Record lasting choices in the affected F-numbered design.
- Reviewers identify the SHA, file, consequence and reproducer. Authors answer with a fix and test or counterevidence. Recheck changed heads. Escalate unresolved scope or guarantee changes to Josh. Leave merging and external reporting to Josh unless delegated.

## Ship new checks behind a flag

New verification features and checks ship behind an experimental flag. They become public (on by default or documented) only when:

1. they have a non-vacuity check, meaning they can be shown to fail on a model that breaks them, and
2. they run clean on the full corpus in CI.

A PR that makes a feature public links both pieces of evidence. Until then, the flag's help text and any docs say it is experimental. Reviewers block a PR that exposes a new check without both.

## Count automatic coverage

Automatic coverage counts only checks driven solely by the requested source and its imports, with no external hints, lookup tables, per-model tuning, or identity-keyed shortcuts, under one policy.

- Source declarations such as `inductive`, `rankings` and `fairness` are inputs. A general heuristic may respond to the structure of a model, never to which model it is. A digest may bind an input or validate a cache.
- Report hinted, tuned and hand-written proofs as labelled benchmarks, apart from automatic totals. Never edit a corpus source to gain coverage.
- [The guard](ci/coverage_guard/guard.py) is part of the required `Gate` for pull requests that can change the automatic route. A pass does not replace the review rule.

## Graduate proof capabilities through the driver

Users supply models, properties and invariants. Vrai picks and runs a strategy to establish them within documented resource limits. A verification capability (a proof strategy, not an individual lemma) stays experimental until its graduating PR links evidence of all five:

1. **Reachability.** The installed certification driver can invoke it through a supported interface.
2. **Automatic selection.** The driver selects it when appropriate, respecting user intent and budgets, without the user naming the proof technique. Explicit selection stays available.
3. **Generality.** It works on an independently written model without model-specific Lean or changes to Vrai.
4. **Measurable benefit.** It expands verified coverage, strengthens a guarantee or reduces verification cost, measured on the cohort.
5. **Sound failure.** Unsupported inputs, exhausted budgets and unsuccessful proofs stay distinguishable from verified violations.

Supporting lemmas and research may land first. Each research milestone names the driver consumer it is meant for and the evidence that would integrate it.

## Write issues

Follow the issue format of upstream spock ([example](https://github.com/leostera/spock/issues/60)).

- Title: `area: what goes wrong`, lowercase after the colon except for names, no trailing period. The area is a crate, command or subsystem (`trace`, `prove`, `spock_engine`, `lean`, `ci`, `raft-rs`). Say the symptom, not the fix: `trace: a log that lost its tail still matches`. A task names what is missing: `props: temporal claims are not inventoried across the corpus`. The `shortcut` label marks a shortcut, not the title.
- Body: short paragraphs, no headings. A bug opens with `At <sha>.`, then one line of context, a minimal repro with real output, what happens and what you expected. A task or shortcut says what is missing, why it matters (for a shortcut: why it was skipped and the risk) and what closes it.
- Keep every fact, link and number. Detail that does not fit (provenance, full SHAs, logs, how-tos) goes last, after a `Notes:` line.

