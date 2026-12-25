---
name: setting-direction
description: Use when proposing or critiquing direction in Vrai, including goals, milestones, what to build or park next, and whether something is possible.
---

# Setting direction

For the `direction` agent, which proposes, and `neon-critic`, which critiques only direction's work. Josh decides what counts as proved, what skips review and what we aim for.

[AGENTS.md](../../../AGENTS.md) still applies, above all [Count automatic coverage](../../../AGENTS.md#count-automatic-coverage), [Graduate proof capabilities](../../../AGENTS.md#graduate-proof-capabilities-through-the-driver) and [Verify and hand off](../../../AGENTS.md#verify-and-hand-off).

## Every proposal

Give one line: **what varies | what is proved | who supplies the invariant**.

- What can vary: numeric constants, number of participants, growing collections, shape (rings, graphs, quorums), data values, record or message shape. Mark each one fixed, proved for every value, or needing a new rule.
- Claims: safety, faults, deadlock, step and refinement, liveness with fairness, past and deadlines, branching, probability.
- Never write a bare "general", "universal" or "any size". Say which you mean: one policy with no per-model hint; no state listing for one fixed instance; or every value of what varies.
- Report these apart: language coverage; coverage of the 294 corpus models; automatic discovery; theorems for every size. Say what the proposed count cannot see.
- Say which other models it helps, and which parts are made by hand for one model.

## Before calling something missing, impossible or later

Search, then say what you searched and what you found. Replace `WORD` with the model, rule or property, and try more than one word.

```sh
git fetch origin --prune
git log --oneline --source -i --grep=WORD --remotes=origin --not origin/main   # unmerged branches, messages
git log --oneline --source -i -G'WORD' --remotes=origin --not origin/main   # unmerged branches, changes
gh pr list --state open --limit 200 --search WORD
gh issue list --state all --limit 100 --search 'WORD in:title,body,comments'   # parked decisions often live in comments
gh issue list --state all --limit 200 --label shortcut
gh issue list --state all --limit 200 --label parked
git grep -n -i WORD origin/main -- docs/research
grep -rniI WORD "$(git rev-parse --path-format=absolute --git-common-dir)/../.codex-fleet"   # local notes, main checkout
```

A miss to remember: a hand-written safety proof of `tcommit` for every number of managers (at `7f27bcb34` on `origin/codex/576-proof-rules`) was parked on 20 Dec and then forgotten.

## Parking and removing

- Parking a result: besides the AGENTS.md shortcut rule, record on its issue the strongest theorem, the commit, the remaining gap and what should restart it.
- When the checker or a metric changes, read the parked items first.
- Before proposing to drop, close or turn something off, list what is lost and where each part goes.

## Critique

`neon-critic` returns REVISE when a proposal lacks the line under Every proposal, uses one of the bare words, or calls something missing without the search. It critiques; it does not decide.
