# C4 reading packet: fairness that fails to translate rejects the model

This packet supports a fresh human reading of claim C4 ("What a `.spock` file means",
[headline claims](../review/headline-claims.md#c4-what-a-spock-file-means)) for PR #499.
**C4 is currently unsigned.** Josh Vera signed it on 2026-12-12 with verdict `holds`, for the
translator at [`be7b246c`](https://github.com/vrai-lang/vrai/tree/be7b246c19932c980e1f0872c10bbbf849a3fffb)
([the row as it stood before PR #499](https://github.com/vrai-lang/vrai/blob/b3f8f12b018db56a659573cd191d36499038f40d/REVIEW.md#sign-offs)).
PR #499 changes three of the declarations that sign-off covered, so it does not carry over,
and the C4 row in [`REVIEW.md`](../../REVIEW.md) is blank. By the owner's decision, signing
again is not a condition for merging #499. It is deferred to
[#583](https://github.com/vrai-lang/vrai/issues/583), with the upstream parity work.

- **Old side:** `be7b246c19932c980e1f0872c10bbbf849a3fffb`, the commit signed on 2026-12-12.
- **New side:** `4dbd2e54ca77249dbca4dddf58d75d53cce501a0`, PR #499 merged with main at
  `f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c`. #499 has since been merged with a later main.
  Refresh this packet against the commit under review before signing.
- **Review tool:** `review.py check` skips a blank row's sign-off but still requires C4's
  excerpts to match the source. With the 2026-12-12 row left in place it reports C4 as stale:
  `trFull`, `trModel`, `fairOf`, the item list, the wording and the hash all changed.

Permalinks below use `O` for the old commit and `N` for the new one:

- `O` = `https://github.com/vrai-lang/vrai/blob/be7b246c19932c980e1f0872c10bbbf849a3fffb/`
- `N` = `https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/`

## 1. The statement, old and new

C4's trusted definition is the function from a checked model to its typed meaning. The
part that changed is how the model's `fairness` setting enters that meaning.

### `fairOf`

Old, [`Tr/Model.lean:339-347` at O](https://github.com/vrai-lang/vrai/blob/be7b246c19932c980e1f0872c10bbbf849a3fffb/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L339-L347):

```lean
/-- The model's fairness, or `[]` where the translator does not model it (as `elab`, which
then lists `fairness` as ignored). -/
def fairOf (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (unit : Nat) :
    List (TFair .empty (Pipeline.Model.selfTy S) S) :=
  match setting st "fairness" with
  | none => []
  | some e =>
    let cx : Cx := { st, unit, fn := "fair", self := some "self" }
    (trFair S 1000 _ cx e).toOption.getD []
```

New, [`Tr/Model.lean:365-373` at N](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L365-L373):

```lean
/-- Only absence supplies a default. A present list must translate in full. -/
def fairOf (st : _root_.Surface.Check.St) (S : TypedTLA.Ty) (unit : Nat) :
    E (List (TFair .empty (Pipeline.Model.selfTy S) S)) :=
  match setting st "fairness" with
  | none => .ok []
  | some e =>
    let cx : Cx := { st, unit, fn := "fair", self := some "self" }
    (trFair S 1000 _ cx e).mapError fun reason =>
      s!"translator: the model's fairness is not modelled ({reason})"
```

### `trModel` and the new `trModelWith`

Old, [`Tr/Model.lean:374-425` at O](https://github.com/vrai-lang/vrai/blob/be7b246c19932c980e1f0872c10bbbf849a3fffb/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L374-L425).
`trModel st` assembled the model directly. Its only fairness line was:

```lean
  let fair := fairOf st S behavior.unit
```

New, [`Tr/Model.lean:400-458` at N](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L400-L458).
The body moved into `trModelWith`, which takes the fairness reader as a parameter and binds
its result. Every other line of the assembly is unchanged.

```lean
def trModelWith (st : _root_.Surface.Check.St)
    (readFair : (S : Ty) → Nat → E (List (TFair .empty (Pipeline.Model.selfTy S) S))) :
    E TModel := do
  ...
  let fair ← readFair S behavior.unit
  ...

/-- **The model `check` accepted, translated, with its typing.** -/
def trModel (st : _root_.Surface.Check.St) : E TModel :=
  trModelWith st (fairOf st)
```

### `trFull` and the new `trFullFrom`

Old, [`Tr/Full.lean:150-202` at O](https://github.com/vrai-lang/vrai/blob/be7b246c19932c980e1f0872c10bbbf849a3fffb/formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L150-L202).
`trFull` recomputed whether fairness translated and used that bit twice:

```lean
  let fairOk := match setting st "fairness" with
    | none => true
    | some e =>
      let cx : Cx := { st, unit := behavior.unit, fn := "fair", self := some "self" }
      (trFair S 1000 (Pipeline.Model.selfTy S) cx e).toOption.isSome
  let leads := if !fairOk then [] else propRefs.filterMap fun ref => do
  ...
  return { ..., ignored := ignoredOf st fairOk propErrs, leads, ... }
```

New, [`Tr/Full.lean:150-202` at N](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L150-L202).
The body moved into `trFullFrom`, which takes the translated model as an argument. The
`fairOk` computation is gone, `leads` is always computed, and `ignoredOf` is called with
`true`:

```lean
def trFullFrom (st : _root_.Surface.Check.St) (translated : E TModel) : E TFull := do
  let t ← translated
  ...
  let leads := propRefs.filterMap fun ref => do
  ...
  return { ..., ignored := ignoredOf st true propErrs, leads, ... }

def trFull (st : _root_.Surface.Check.St) : E TFull :=
  trFullFrom st (trModel st)
```

## 2. Definitions the statement depends on

All links are at N unless marked. None of these changed in PR #499 except where noted.

| Declaration | Where | Role |
|---|---|---|
| `trFair` | [`Tr/Model.lean:185-186`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L185-L186) | Translates the fairness setting through `trFairIn`. See the accepted and rejected forms below the table. |
| `trFairIn` | [`Tr/Model.lean:145`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L145) | The list traversal behind `trFair`. A failure anywhere in the list fails the whole list. |
| `setting` | [`Tr/Model.lean:212-214`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L212-L214) | The winning `fairness` entry, so `none` means the setting is absent. |
| `stateless` | [`Tr/Model.lean:375-380`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L375-L380) | The assumption-only branch of `trModelWith`, which returns before fairness is read. |
| `trModel_typed` | [`Tr/Model.lean:464-468`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L464-L468) | Unchanged statement: every model `trModel` returns is typed. |
| `ignoredOf` | [`Tr/Full.lean:136-148`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Full.lean#L136-L148) | Unchanged definition. Its `fairOk` argument is now `true` on both routes. |
| `accept`, `accept_iff`, `accept_typed` | [`Tr/Accept.lean:22-54`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Accept.lean#L22-L54) | Unchanged text. Acceptance requires `trFull st = .ok t`, so it now also requires the fairness list to translate. |
| `tr_meaning_of_accept` | [`Tr/Reading.lean:105`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Reading.lean#L105) | Unchanged text. Links the accepted model to the front end's reported meaning. |
| `trRefine` | [`Tr/Refine.lean:67-78`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Refine.lean#L67-L78) | Unchanged. Its `ignored.contains "fairness"` check can no longer fire. The model's fairness now fails earlier, inside `trFull`. |
| spec fairness in `trSpec` | [`Tr/Refine.lean:42-48`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Refine.lean#L42-L48) | Unchanged. Already refused a spec whose fairness failed. |
| effect model fairness in `trFx` | [`Tr/Fx.lean:222-228`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Fx.lean#L222-L228) | Unchanged. Already refused failed fairness. |
| `trModelSym` | [`Tr/Sym.lean:41-45`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Sym.lean#L41-L45) | Unchanged. Calls `trModel`, so it inherits the refusal. |
| `FairViews.sourceModel` | [`Tr/FairViews.lean:121-129`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/FairViews.lean#L121-L129) | New. The experimental projected-fairness reader passed to `trModelWith`. It fails unless every action and view translates. |
| `FairViews.checked` | [`Tr/FairViews.lean:175-189`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/FairViews.lean#L175-L189) | Changed. Previously called `accept`. Now runs `Front.run`, `trFullFrom st (sourceModel st)` and `disciplineOf` inline, because ordinary `accept` now refuses the `changes:` views this command exists to read. |

**Forms `trFairIn` accepts and rejects**
([`Tr/Model.lean:145-183`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L145-L183)).
It accepts the following, nested in any combination:

- a list `[c1, ..., cn]`, whose translated entries are concatenated in order;
- a block with no statements, read as its tail expression;
- a single call `weakly_fair(A)` or `strongly_fair(A)` with exactly one unnamed argument.
  `A` must be a path to an action or a one-parameter closure over the state, and its body
  must translate. A singleton call needs no surrounding list;
- `for all x in D { c }`, when `D` is a domain the translator can enumerate and the binder
  is a plain variable. An empty domain gives `[]`;
- a path to a function with no parameters and no statements, whose tail is itself one of
  these forms.

It rejects everything else, with an error. That includes a call with a named argument such
as `changes:`, or with more than one argument; any other call name; an argument that is
neither an action nor a closure; an action body the translator cannot read; a binder
pattern that needs `let`s; a domain it cannot enumerate; a function with parameters or
statements; and running out of fuel. A failure anywhere fails the whole setting.

Every constructor of a typed `Model` in `Surface/Tr` was checked for a fairness fallback.
`trModelWith` (via `fairOf` or `sourceModel`), `trSpec` and `trFx` all fail on a failed
fairness translation. `FairViews.install` replaces fairness with rows that already
translated. `Alpha` and `FxAlpha` only re-type an existing model. The remaining fallbacks
in `Surface/Tr` are listed, with their roles, in
[F0019 "Failure handling in `Surface/Tr`"](../F0019-surface-semantics.md).

## 3. What changed, and why

**Before.** A present `fairness` setting that `trFair` could not translate became the empty
list. The model was accepted. `trFull` separately noticed the failure, put `fairness` (and
`properties`, if present) in `ignored`, and dropped leads-to requests. `ElabProps` and
`trRefine` refused models with ignored fairness, so temporal and refinement verdicts were
withheld. Safety verdicts were still issued, and every consumer of `t.model.M.fairness`
that did not also read `ignored` saw a model with no fairness at all.

**After.** Only an absent setting means "no fairness". A present list must translate in full,
or `trModel`, `trFull` and `accept` fail with
`translator: the model's fairness is not modelled (<cause>)`. A list that translates to `[]`
(a valid expansion over an empty domain) is still accepted. A list where some entries
translate and one does not is refused, not truncated.

**Why.** The empty list was indistinguishable from "this model asks for no fairness" to any
reader of the typed model that did not consult `ignored`, for example the symmetry route
(`trModelSym`) and any `Model`-level theorem applied to `t.model.M`. A model whose
meaning silently differs from its source is exactly what C4 is meant to exclude. Rejection
makes the failure impossible to miss.

**Consequences the owner should weigh.**

1. **Safety verdicts are withheld for these models.** Fairness does not affect reachable
   states, so the old safety verdict on such a model was not wrong. It is now refused
   anyway, because acceptance is all or nothing. Today this covers every model with a
   `changes:` fairness view and every model whose fairness names an action body the
   translator cannot read.
2. **"Visible" becomes "refused".** The signed C4 note says unsupported fairness "must
   remain visible". Before, it was visible through `ignored`. Now it is visible as the
   refusal reason, and `ignored` never lists `fairness`.
3. **The experimental projected-fairness commands take a separate route.** They pass
   `sourceModel` instead of `fairOf` to `trModelWith`. That reader installs the source action
   of every row and fails if any action or view fails to translate. These commands are
   diagnostics, not C4's ordinary meaning, but they now share C4's assembly code.

## 4. Regression evidence

The fixture is [`formal/Pipeline/scripts/fair-translation.spock`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/scripts/fair-translation.spock)
with its driver [`fair-translation.lean`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/scripts/fair-translation.lean).
It has four models over one state type. `plain` has no fairness. `translated` has two
conditions that translate. `broken` has one weak condition on an action whose two-binder
`sum` the translator does not handle. `partial` has one good condition and one broken one.
The driver requires `plain` and `translated` to be accepted with the right strengths, and
`broken` and `partial` to be refused with the exact error.

Runs for this packet, using stock Lean 4.37.0 on the merged tree and the source graph
exported by the in-tree `surface_ast_dump`:

- **Main fails.** Main's `Tr/Model.lean` (at `f43eaed7`), compiled against otherwise identical
  dependencies, fails the driver's assertion:
  `error: broken: accepted with 0 fairness entries`.
- **This branch passes.** The same driver on the merged tree reports:
  `broken: translator: the model's fairness is not modelled (translator: not yet this quantifier)`
  and the same for `partial`, then exits 0.

- **The merged tree compiles.** Every module that imports `Tr.Model`, directly or
  transitively, compiled with stock Lean, except the 42 verdict modules under
  `Pipeline.Proofs` (901 modules including dependencies). Those 42 heavy verdict modules
  are covered only by the hosted `pipeline.yml` build, not by this local run or an ordinary
  lean-full run. `temporal.lean`, `WholeJointTest.lean` and `WholeTemporalTest.lean` also
  pass on the merged tree.
- **Axioms.** Every constant of the 24 changed Lean modules (975 theorems among 2230
  constants), plus `tr_meaning_of_accept`, depends only on `propext`, `Classical.choice` and
  `Quot.sound`. No `sorryAx`.

[`scripts/temporal.lean`](https://github.com/vrai-lang/vrai/blob/4dbd2e54ca77249dbca4dddf58d75d53cce501a0/formal/Pipeline/scripts/temporal.lean)
now requires the `ignored` and `fairness_only` models, both with a `changes:` view, to be
refused by both `pipeline props` and `pipeline verdict`. CI runs both fixtures in the
`build` job of `pipeline.yml`, along with the two ledger tests the PR changed.

The hosted runs cited in the PR description (baseline, fixed run, corpus differential,
both lowering profiles, lean-full and experimental-fragment) ran on the PR's earlier heads
(`dd6469f8` and `36ff31d3`), before this merge with main. They show the behaviour of the
change, not of this exact tree. The PR description names the runs on its final head.

## 5. Questions to answer before signing

These are for the deferred reading in [#583](https://github.com/vrai-lang/vrai/issues/583).

1. **Rejection versus visibility.** The 2026-12-12 note says unsupported fairness "must
   remain visible". Is a refusal with the cause an acceptable way to meet that, given that
   `ignored` no longer ever lists `fairness`?
2. **Safety on refused models.** Is it intended that a model with a `changes:` fairness view,
   or an untranslatable fairness action, now gets no Lean safety verdict, even though
   fairness cannot affect safety?
3. **Empty versus absent.** Absence and a list that translates to `[]` both give no fairness.
   Is `[]` from a valid expansion over an empty domain an acceptable meaning, or should a
   present but empty list also be flagged?
4. **Partial lists.** A list with one good and one bad condition is refused rather than
   truncated. Confirm that no reader should ever see the good half.
5. **Parameterised assembly.** `trModelWith` and `trFullFrom` accept any fairness reader or
   translated model. Does C4 cover only the instance `trModelWith st (fairOf st)`, with
   `FairViews.sourceModel` outside the claim? If it is inside, note that `sourceModel`
   uses only the `source` action of each projected row and discards the first component of
   `requests`.
6. **Dead branches.** `ignoredOf`'s `fairOk` parameter is now always `true`, and
   `trRefine`'s `ignored.contains "fairness"` check can no longer fire. Is it acceptable to
   leave both in place for this change, with cleanup separate?
7. **Stateless models.** The assumption-only branch of `trModelWith` returns before fairness
   is read. That relies on `check` refusing a `fairness` setting on a model without `init`,
   `next` or a spec. Is that reliance acceptable?
8. **Rust agreement.** This change is Lean only. Spock's Rust checker may still accept some
   of these models. The claim says
   agreement with the Rust binary is empirical. Does the claim's wording need to say that Lean
   now refuses models the Rust checker accepts?
