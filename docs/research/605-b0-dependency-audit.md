# #605 B0 dependency audit: checker design (frozen)

Status: design frozen at the commit that adds this file. I wrote it without
reading the b0 lane's checker. The checker and its controls follow it.
Changes to the design after the freeze are listed at the end with their
reasons.

## Purpose

The B0 replacement contract must not depend on `Pipeline.Surface.Tr` or
`Pipeline.Surface.Verify`. This audit decides that question for named
theorems, independently of how the contract is built. It reports:

- every constant the theorem depends on;
- every module those constants live in;
- every module its own module imports;
- every compiled or opaque trust it takes on.

It compares all of this with a reviewed inventory. It fails on any
forbidden dependency, on any unreviewed change, and on any copy of a
forbidden definition under another name.

## Inputs

A config file with one directive per line:

```
root <theorem>                 # repeatable; the endpoints being certified
forbid <module prefix>         # repeatable; e.g. Pipeline.Surface.Tr
legacy <module prefix>         # its modules are fingerprinted so copies can be recognised
legacy-list <path>             # every legacy module of the audited revision; required with legacy
axiom <name>                   # repeatable; allowed axioms (default: propext, Classical.choice, Quot.sound)
inventory <path>               # the reviewed inventory to compare with
shared <name> <legacy> <identity>  # repeatable; a reviewed match whose shape is not legacy's own
```

The checker is a Lean file generated per run. It imports the roots'
modules and the `legacy` modules, then runs the walk. It runs through
`lane_lean.py` on the pinned toolchain against the build directory under
audit.

## (a) Dependency walk

- **Constants.** This is the transitive closure from each root over the
  kernel environment. The successors of a constant are:
  - every constant used in its type;
  - for definitions, theorems and opaques, every constant used in its
    value, which includes proof terms;
  - for an inductive, its constructors and its whole mutual family;
  - for a constructor, its inductive;
  - for a recursor, its inductives and every constant in its rules;
  - for a quotient constant, its type only.

  The walk stops at nothing except the pinned core library (`Init`, `Std`,
  `Lean`). Core constants are recorded by name, but their own successors
  are not followed. Each reached constant keeps one parent edge, so every
  finding prints a shortest path from its root.
- **Compiled successors.** The walk records every `implemented_by` target
  and every `extern`. It then follows the `implemented_by` target's closure
  as a separate compiled closure, recording the edge kind. A forbidden
  module reached only through compiled code still fails, but its findings
  are labelled `compiled`.
- **Module closure.** This is the set of modules that own the reached
  constants, from both the kernel closure and the compiled closure.
- **Import closure.** This is the transitive import graph of each root's
  module, read from the environment header. It catches a forbidden import
  that no reached constant uses. An unused forbidden import is reported as
  `import-only`. It fails, because the contract forbids it.

## (b) Re-exports, indirection and copies

- **Re-exports and aliases** (`export`, `open … renaming`, notation and
  macros) are resolved at elaboration time to the original constant. The
  walk therefore reaches the original name and its module, and fails on it.
- **Indirect definitions** (an `abbrev`, a wrapper `def`, an instance
  field, a structure literal, a proof that uses a legacy lemma) are reached
  through values and proofs.
- **Copies.** A definition copied out of a forbidden module and renamed
  passes every name and module check. Two mechanisms catch it:
  1. **Architectural inventory diff.** The reviewed inventory lists every
     non-core constant reached, with its module, a structural
     fingerprint and a qualified identity (change 7). Any new constant,
     removed constant, or changed fingerprint or identity is a diff, and the strict mode refuses an unreviewed diff.
     A copy appears there as a new constant in a contract module. A
     reviewer must then accept it.
  2. **Legacy fingerprint match.** The structural fingerprint is computed
     without names. A constant reference contributes the referenced
     constant's own fingerprint, a self or mutual reference contributes a
     placeholder, a core reference contributes the core name, and the
     fingerprint includes universe parameters by position. The audit
     computes the fingerprint of every constant in the `legacy` modules. A
     reached constant outside them that has the same fingerprint is
     reported as `copy of <legacy name>` and fails. This label is a
     courtesy on top of mechanism 1, which is the gate. An edited copy
     differs in fingerprint and is caught only by the diff.

  The fingerprint is a 64-bit Merkle hash, computed in Lean over the
  strongly connected components of the reached graph, with Lean's own
  `Expr.hash` applied to each body after its references have been
  replaced. A body changed to a colliding 64-bit value would not move it.
  The inventory still lists constants by name, so this collision gap
  affects only changed bodies under an unchanged name. It is stated in the
  inventory header.

## (c) Trust reporting

For every reached constant, the audit reports each of the following and
checks it against the inventory:

- `axiom`, with axioms outside the allowed list failing (`sorryAx`,
  `Lean.ofReduceBool` and `Lean.trustCompiler` always fail);
- `opaque`, including `partial` definitions;
- `implemented_by <target>`;
- `extern`;
- `unsafe` (fails).

Core-library compiled code is trusted and not reported. This is the same
trust as the #577 audit's T2, and it is stated in the inventory header.

## (d) Reviewed inventory format

The inventory is a UTF-8 text file. Its lines are sorted within each
section, with tab-separated fields, so that a diff is reviewable:

```
# b0-dep-audit inventory v2
toolchain <lean version>
root <name> <statement fingerprint> <sha256 of the statement's pp.all print>
module <name> <kernel|compiled|import-only>
const <name> <module> <kind> <fingerprint> <identity> <via: kernel|compiled>
trust <name> <axiom|opaque|implemented_by T|extern>
copy <name> <legacy name>
forbidden <name> <module> <path root -> ... -> name>
```

`--inventory` writes it, and the default mode compares with it. The
comparison prints `+`, `-` and `~` lines per section and exits 1 on any
difference, or on any `forbidden`, `copy`, disallowed `trust` or `unsafe`
line, even when that line is in the reviewed file.

## (e) Weakened statements behind a successful receipt

A receipt (a runtime record that says the check passed, or a theorem that
still compiles) does not bind what was proved. The inventory therefore
pins each root's statement twice:

- by its structural fingerprint, which moves when the statement or any
  definition it mentions changes;
- by the SHA-256 of its full print.

A root whose type changes fails the comparison even if every receipt
still says `ok`. Controls:

- a conclusion weakened to `P ∨ True`;
- a premise strengthened to `False`, which is the vacuous form;
- a definition the statement mentions, weakened under the same name;
- a root replaced by an `axiom` of the same type;
- a proof closed with `sorry`.

Each sits beside a receipt value that reports success, and each must fail.

## Controls

These are fixture modules under `formal/experimental/b0dep/Fixtures`,
built against an M8.2 build that has the legacy modules. Each control
states the verdict it expects:

| Control | Expected |
| --- | --- |
| clean theorem with no legacy use | pass, inventory matches |
| direct use of `Tr.accept` in the statement | forbidden |
| legacy use only in a proof | forbidden |
| re-export through `export` | forbidden |
| `abbrev` wrapper | forbidden |
| instance field | forbidden |
| `implemented_by` a legacy-using function | forbidden (compiled) |
| unused legacy import | forbidden (import-only) |
| copied-and-renamed legacy definition | not forbidden by name; inventory diff and `copy of` |
| derived instances of an enumeration the size of a legacy one, and its `_sizeOf` (changes 9, 10) | pass, each with an `exempt` line |
| the same comparison by hand, and a copied legacy function on an enumeration (change 9) | `copy of` |
| that function copied privately, through `addAndCompile`, tagged as a sparse `casesOn`, or by a macro inside an enumeration's range, and a copy of a private legacy function (change 10) | `copy of` |
| the other constructions of an inductive and the matcher of a `match` (change 11) | pass, each with an `exempt` line |
| that function as `ctorIdx` or `noConfusionType` of a `Prop` inductive or as `ctorIdx` with `genCtorIdx` off, through one recursor, under a splitter's name, tagged as a matcher, auxiliary recursor, `noConfusion` or `casesOnSameCtor`, or with a forged sparse `casesOn` registry entry (change 11) | `copy of` |
| the weakening controls in (e) | fail |

## Changes after the freeze

The design above was committed at 68ba401e1 before the b0 checker was
read. Changes 1 to 4 came from building and running the controls, before
the b0 checker was read. Change 5 came after reading `B0V1Inventory.lean`
at f4cbf11a7, and it gives this checker the same subject-only environment
the b0 walk has. That makes the two walks less independent on this
point.

1. Configs take an `import` directive. The audit file imports the
   listed modules, so a config can load the legacy modules for copy
   matching without the contract importing them.
2. Fingerprints leave out theorem proofs. A theorem's fingerprint covers
   its statement only; its proof is still walked for dependencies. Proofs
   are irrelevant to what a theorem says, and hashing them made the first
   audit run past five minutes.
3. Copy matching only considers substantial declarations: definitions
   and opaques whose value has depth at least 6 and mentions a non-core
   constant, and inductives whose constructors mention a non-core
   constant. Generated declarations (matchers, auxiliary recursors,
   `noConfusion`, `noConfusionType`, `ctorIdx`, and until change 10
   internal names) never count; change 11 makes them candidates again,
   exempt only by a rebuild. Without this, any two enums of the same size matched, and so
   did every structure of two `Nat` fields through its generated
   `noConfusionType`. A copy too small to pass the filter still changes
   the inventory, which is the gate.
4. `unsafe` fails only in the kernel closure. The compiled closure of a
   `partial` definition has `_unsafe_rec` helpers; they are reported as
   trust lines and do not fail.
5. Legacy fingerprints come from a separate Lean process that imports
   only the `legacy-import` modules. Lean shares realized auxiliary
   declarations (match equations, splitters) by name across modules, so
   loading the legacy modules beside the subject let the walk reach the
   legacy module's private copies of them. The B0 v1 `Run.verified` at
   f4cbf11a7 reached 16 such constants in `Tr.FragmentBlocks` and
   `Tr.FragmentFields` that its own build never had.
6. Legacy fingerprints cover every configured legacy module. The
   separate process loads every compiled module under each `legacy`
   prefix on the Lean path, the audit fails if a prefix has none, and it
   fails unless the process reports loading exactly those modules. The
   `legacy-import` directive is gone. Before this, both B0 configs listed
   only `Tr` modules, so a renamed copy of `Pipeline.Surface.OfElab`
   (`Verify.lean:40-41`) passed unrecognised. The `VerifyCopy` control
   shows it now, and the pre-fix checker missed it.
7. Each `const` line pins an identity: a 64-bit hash of the constant's
   own declaration with every reference by qualified name (for an
   inductive, also its constructor and family names). The name-free
   fingerprint is kept for copy matching. Two structurally identical
   inductives share a fingerprint, so pointing `def pick : Type := B` at
   `A` changed nothing the inventory recorded and could weaken
   `P A ∧ P pick`. The `Pick` control shows the identity change, which
   the pre-fix checker did not report. Changes 6 and 7 followed an
   independent review of 2ab81d50e.
8. Legacy coverage comes from a reviewed list, not from the Lean path.
   Change 6 took the legacy set from whatever was compiled, so a build
   with some legacy modules passed with only those fingerprinted. The
   sealed source installation at cd26ecc94 has 22 of the 706 `Tr`
   modules, and change 6 accepted it with 23 legacy modules in all. A
   config with `legacy` must now name a `legacy-list`. For codex/b0,
   that is `b0-legacy.list`: all 707 legacy source modules, taken from
   git at 07ae57dfc, f4cbf11a7 and cd26ecc94, which agree. Before any
   Lean run, the audit refuses a build that lacks a listed module, a
   compiled legacy module that is not listed, a list entry outside the
   prefixes, and a prefix with no entry. On the installation it reports
   685 missing. `b0-v1-source.conf` is the nine-root config for the
   source profile. A real audit therefore needs every legacy module
   compiled beside the subject build.
9. Derived enumeration instances are not subject candidates, and a
   config can pin a reviewed match. The full 707-module run (OPS-94,
   `g8`) failed both packets with the same 16 `copy` lines, six
   fingerprints in all. Eleven were what `deriving DecidableEq` and
   `deriving BEq` generate for a fieldless enumeration (`ofNat`, the
   instance, the `ctorIdx` comparison): their fingerprint is fixed by
   the constructor count, so every two-constructor enumeration matched
   `Fragment.DualTail.Kind` and every four-constructor one matched
   `Temporal.Role`. These were exempted by declaration range; change 10
   replaces that rule, which let a rangeless copy through. Legacy
   derived instances keep their fingerprints, so a hand-written copy of
   one still fails. The other five lines were
   hand-written and were reviewed one by one against git history: the
   legacy side restates `Surface` definitions that predate it
   (`literalForm` was proved equal to `untypedLiteral` on every
   `IntOperand`), and
   `F0029.Frame.Assumption` has the field types of a one-segment path
   expression. They are `shared NAME LEGACY IDENTITY` lines in
   `b0-v1-source.conf`. A pin holds only at the subject's identity and
   only against that legacy name; otherwise the copy fails again and the
   pin fails as stale. The `Assumption` pin rests on shape alone: no
   history shows `Assumption` predates `LocalRef`. `Assumption` came in
   25c40e5c5 (2026-12-19, #548), six days after legacy `LocalRef`
   (b98f41e74, 2026-12-13, which added it to `Tr/FragmentLetInput.lean`). `ModelInputs`
   imports only `Frame`, but other f0029 modules in that commit's tree,
   which it neither added nor changed (`LostUpdateDifferential`,
   `RowControls`), import translator modules, so its author had the
   translator in view. Open: fingerprints do not unfold aliases. Legacy
   `LocalRef.name` returns `SExpr`, an alias of `Surface.Expr`, so the
   same constructor application in `F0029.Frame.Assumption.expr` does
   not match it. A faithful copy of any legacy definition whose type
   mentions a legacy alias (`SExpr`, `SFn`, `LocalWrites`) is therefore
   not recognised by fingerprint, only by the inventory diff.
10. Exemptions are rebuilt, not read off ranges, and private and internal
   definitions are candidates. An independent review of 3a05649a3 found
   that change 9 treated a missing range as inside the enumeration's: an
   `elab` that adds a verbatim copy of legacy `Role.rank` with
   `addAndCompile` has no range and passed. Ranges also do not show that
   a deriving handler wrote a definition: a macro that writes an
   enumeration and a definition gives both the macro call's range. And
   `copyCandidate` dropped every name with an internal component, which
   includes every `private def` on both sides (legacy `Tr` has about
   1600 private declarations), so a verbatim private copy was never a
   candidate. Now:
   - Private and internal names are candidates. The auxiliary
     definitions of a recursive or `partial` definition (`_f`,
     `_unary`, `_unsafe_rec`) hold its body, so they are candidates too.
   - A subject definition is exempt only when Lean's own generator,
     run again in a scratch copy of the environment, builds a definition
     of the same fingerprint, and every exemption is an `exempt KIND
     NAME ANCHOR LEGACY` line of the inventory, with the legacy names of
     its fingerprint. `derived`: what `deriving DecidableEq, BEq`
     builds for a fresh enumeration of the same constructor count (the `ofNat` table too, which has no range and
     which the derived `DecidableEq` instance does not mention: only
     its proofs reach it, through `ofNat_ctorIdx`). A derived definition
     must also be of its enumeration's module and have no range or one
     inside the enumeration's, so a hand-written copy of stock code still
     fails. `sparseCasesOn`: the
     sparse `casesOn` `mkSparseCasesOn` builds from its recorded
     inductive and constructors. `sizeOf`: the `_sizeOf` function
     `mkSizeOfFn` builds from its recursor. `splitter`: the match
     splitter `Match.getEquationsFor` builds for its matcher. Rebuilds
     are compared by fingerprint because a rebuilt splitter's own
     auxiliary declarations are named after the auditing module.
   - `ctorIdx` and `noConfusionType` are dropped by name only when the
     prefix is an inductive. (The reason this change gave, that the
     inductive's elaboration takes the name first, is wrong: Lean
     generates neither for a `Prop` inductive. Change 11 removes the
     rule.)
   - The legacy side keeps every legacy name of a fingerprint, so a pin
     covers only the legacy definition it names. A later legacy
     definition of the same shape is a copy line of its own.
   The `Derived` controls now also fail a private copy, a copy of a
   private legacy definition, an `addAndCompile` copy, a copy tagged as
   a sparse `casesOn`, macro-written copies inside an enumeration's
   range, and a hand copy of stock code in another module on the lines
   the enumeration spans in its own. On the 707-module build, private
   and internal inclusion surfaced 8123 raw (subject, legacy) matches
   before the rebuilds, on 527 subject definitions: 500 sparse
   `casesOn`, 19 splitters and 8 `_sizeOf` functions. Each is rebuilt by
   Lean's generator to its own fingerprint, so all are forced. In all,
   1038 generated definitions are exempt (867 sparse `casesOn`, 111
   splitters, 30 derived and 30 `_sizeOf`), most with no legacy match. The 597 new candidates (579 `_f`, 10 private, the rest
   `_unary`, `_impl`, `_aux`, `_mutual`) match no legacy definition.
   Open after this change (closed by change 11): matchers, auxiliary
   recursors and `noConfusion` were still dropped on Lean's registry
   tags, which any `elab` can set; nothing rebuilt them. Fingerprints
   still do not unfold aliases (change 9).
11. Nothing is dropped by name or tag; every exemption is a rebuild. An
   independent review of 4899d584d found three holes, each with a
   verbatim copy of legacy `Role.rank` that passed. Change 10's name rule
   dropped `I.ctorIdx` and `I.noConfusionType` whenever `I` is an
   inductive, but Lean generates neither for a `Prop` inductive, so both
   names are free for a plain `def`. A copy added with `addDecl` under a
   name tagged with `Match.addMatcherInfo`, `markAuxRecursor` or
   `markNoConfusion` was dropped on the tag. And three of the four
   rebuild comparisons had no control: deleting the `sizeOf`, splitter
   or sparse `casesOn` comparison left every control green. Now
   `copyCandidate` drops nothing by name or tag, on either side, and a
   subject definition is exempt only when one of these rebuilds, in a
   scratch environment, gives its fingerprint:
   - `construction I`: a twin of `I`'s inductive family, every type and
     constructor renamed under `B0Dep.Twin` and nothing else changed, is
     added to the kernel (with the recursors of nested occurrences
     registered, as the inductive elaborator's `addAuxRecs` does), and
     Lean's generators run on it in the elaborator's order: `casesOn`,
     `recOn`, `ctorIdx`, `ctorElim`, `noConfusion` (with
     `noConfusionType` and the per-constructor ones), `below`, `brecOn`,
     then `IndPredBelow.mkBelow`. A subject definition named after `I`
     or one of its constructors is exempt when the twin's construction
     of the same name has its fingerprint. Each generator decides what
     to build, so a `Prop` inductive's twin has no `ctorIdx`.
   - `matcher F`: `Match.withMkMatcherInput` reads the discriminants and
     the patterns of the alternatives back from the matcher's type, as
     Lean's splitter construction does, and `Match.mkMatcher` builds the
     matcher again under a fresh name. A faithful rebuild was feasible,
     so registered matchers are not merely left as candidates.
   - `sameCtor I`: `I.match_on_same_ctor` and its `het` auxiliary,
     written by `deriving DecidableEq`, rebuilt by `mkCasesOnSameCtor`.
     It registers a matcher too, so it is rebuilt as what it is and
     never as a `match` matcher.
   - `sizeOf`, `splitter` and `sparseCasesOn` as in change 10. A sparse
     `casesOn` tag without a rebuilt match now falls through to the
     other rebuilds instead of ending the check (the per-constructor
     `elim` is tagged without recording any `SparseCasesOnInfo`).
   Each rebuild runs with `Elab.async` off, so the kernel rejects a bad
   declaration inside the rebuild, and any failure, running out of
   heartbeats included, leaves the definition a candidate. The registry
   that records a sparse `casesOn`'s inductive and constructors is
   private to Lean, but a `module` with `import all
   Lean.Meta.Constructions.SparseCasesOn` writes it, so the
   `DerivedForge` control forges an entry. New controls, each a copy of
   `Role.rank` or `Role.viaRec` that must fail: `PQ.ctorIdx` and
   `PQ.noConfusionType` of `inductive PQ : Prop`, `Tri.ctorIdx` of an
   inductive elaborated with `genCtorIdx` off (its twin has a `ctorIdx`,
   so only the fingerprint comparison refuses it), `Quad.viaRec` through
   one `Nat.rec`, a private `Quad.pick.match_1.splitter`, and
   `Quad.match_77`, `Quad.auxRec`, `Quad.noConf` and
   `Quad.match_on_same_ctor` with their tags. Each comparison was
   replaced by `true` in turn, and the twin comparison also by "the twin
   has that name": every mutant turned its own probe green. That did
   not show that the matcher comparison itself bites: `Quad.match_77`
   has a type that is not a matcher's, so its rebuild throws and only
   the failure path was exercised, and weakening the comparison
   `== some own` to `.isSome` kept every control green. `Quad.match_88`
   closes that: it has `Quad.pick.match_1`'s type and `MatcherInfo` and
   a different well-typed value (always the wildcard alternative), so
   its rebuild succeeds and prints differently. It must not be exempt
   and must be a `copy` of `LegacyFix.Derived.Role.wild`, which has its
   fingerprint; with the comparison weakened to `.isSome` it is
   exempt and the control fails. The audit at 4899d584d passes the
   seven tag and name probes (it already fails the other three).
   Scope of the sign-off: an exempt matcher whose fingerprint matches a
   legacy definition's means the same pattern table, which is treated as
   forced. The anchor named on a matcher's exempt line
   (`n.getPrefix`) is a label only and is not verified, and a
   construction is exempt only as the generator output of its
   inductive.
   On the 707-module build, D1 on both packets has the same five copy
   lines, the reviewed pins, and the same `const` lines as before. Of
   the definitions that the tags and names used to drop, 2891 are now
   checked: 2888 are exempt by a rebuild (1894 matchers, 988
   constructions, 6 `casesOnSameCtor`), 435 of them with legacy matches
   that would otherwise be copy lines (396 matchers, 39
   constructions). Three are candidates with no legacy match:
   `simS_bind.match_1_9`, `simS_bind.match_1_13` and
   `enS_bind.match_1_10`, matchers whose rebuild from their own type
   builds a different term. 68 former candidates (`ctorElimType`,
   `brecOn.go`, `ctorIdx._impl`) are now exempt as constructions, none
   with a legacy match. Exemptions number 3994 in all, candidates 2233.
   Open: fingerprints still do not unfold aliases (change 9).
12. Copy matching now also compares fingerprints after expanding type
   abbreviations in each environment. A reference to a definition with
   Lean's `abbrev` hint and a declared type that is a `Sort` contributes
   its body at the reference's universe levels. This applies recursively
   in types and values. Ordinary definitions, term abbreviations and
   abbreviations with term parameters keep their original treatment.
   The audit takes the union of the raw matches and the expanded matches
   for each candidate and lists both sets of matches on exemptions.
   Statements, `const` lines, identity pins and generator comparisons
   still use the original unexpanded terms. A pin covers only its named
   pair at the reviewed subject identity.

   The `TypeAlias` control uses the real `Surface.Expr`. The legacy
   `pair` uses `SExpr`, and the subject `triple` uses a chain of two
   aliases. At 43d4f8f84 both copies escaped the check. Both now fail
   while a different list length stays unmatched. The same comparison
   exposes the `Assumption.expr` and `LocalRef.name` pair from change 9.
