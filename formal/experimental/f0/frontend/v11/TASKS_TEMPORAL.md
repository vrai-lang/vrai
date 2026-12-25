# Temporal properties and fairness: the interface of 14T

`properties = [..]` and `fairness` were omissions of every v1.1 claim. This lane judges them for finite models without
constraints and without a symmetry. Nothing of 12R changes: `readR`, `RefineStatementV11` and the pinned inputs are
used as they stand.

| File | What it is |
| --- | --- |
| `V11Temporal.lean` | The reader `readT`, formulas, fairness, behaviors, lassos, and what they mean. Part of the statement. |
| `../statement_v11/TemporalStatementV11.lean` | The claim. Its files are listed in `p1_temporal.json`, unsigned. |
| `V11TemporalCert.lean` | Boolean checks for the kernel, with their soundness. |
| `V11TemporalSplit.lean` | The same proof of a property checked state by state (`judged_each`), so that a table can be checked in slices. The CLI uses it. |
| `V11TemporalQuote.lean` | `temporal%`, `lasso%`, `proof%`, `paths%`, `stuckProof%`: literals from a graph and a certificate. |
| `V11TemporalSearch.lean` | Untrusted search. No proof may import it. |
| `V11TemporalLinear.lean` | The same proofs in time linear in the product, for properties that hold. Untrusted too. |
| `V11TemporalTargets.lean`, `V11TemporalControls.lean` | The three corpus models, and the controls. |
| `controls/temporal/` | The sources of the controls, the runner and its `justfile`. |
| `../v11_temporal/` | The audit of the Lasso library, by itself. Nothing here imports it. |

```
cd controls/temporal
just build BUILD LEAN
just controls BUILD OUT LEAN DUMP [SPOCK]
just p1 BUILD
just pins BASE
just lasso WORK
```

## Status

| Checkpoint | Result |
| --- | --- |
| 1. Dependency | Passes, see below. The library is not used. |
| 2. Request | `readT`, `attachedT`, `safeR_of_safeT`, `TemporalStatementV11` |
| 3. Labels | `exactly`, `Fairness.idle_iff`, `Fairness.took_iff`, `Fairness.kept_sound`, `TemporalContext.answered_iff` |
| 4. Refutation and closure | `violationT`, `exclusiveT`, `closes_sound`, `stops_sound` |
| Positive gate | Closed for the two targets, by a checked product of this lane (`Empty.sound`, `sat_all`, `holds_of`) |

| Model | Claim |
| --- | --- |
| `tide_ferry::windows_missed` | `refuted ⟨3, 0⟩` by Closed, Open, back to 0. Omits `expect@5`. |
| `tide_ferry::windows_missed` without `weakly_fair(turn)` | `refuted ⟨3, 0⟩`: Closed stutters. A changed source of `run.py`. |
| `tide_ferry::recurring_windows` | `holds [⟨3, 0⟩]`, `Full` |
| `consensus::live` | `holds [⟨5, 0⟩]`, `Full` |

These are the only corpus models that this lane has judged. 14C has the other models with
`properties`: see [TASKS_W14C.md](../cli/TASKS_W14C.md).

## Checkpoint 1: the Lasso library

Upstream `verse-lab/Lasso` at `83ef1ac89101ad406e553528e93eaf9d64d830a1`, built by itself with Lean 4.37.0 from a local
cache of its packages, without the network. Its own toolchain file says 4.37.0-rc1.

- Its packages are `lentil` `08229d58` (upstream `verse-lab/Lentil`), `batteries` `87486d54` and `aesop` `637fdbb8`.
  `lake-manifest.json` pins them.
- `LassoAudit.lean` collects the axioms of every constant of every module of `Lasso`: 9278 constants, 6381 of them
  theorems, rest on `propext`, `Classical.choice` and `Quot.sound` and nothing else. So there is no `native_decide`
  under any of them. The audit fails on any other axiom, and if a module of `Pipeline`, `InteropLentil`,
  `InteropLasso`, `SpockIR` or `Surface` is loaded.
- A text search of the sources of Lasso and Lentil finds no use of `native_decide`, `sorry`, `axiom`, `extern` or
  `implemented_by`, only words in comments.

The library translates formulas to automata. It has no proof of the product or of a fair continuation, and with
it every proof would load four packages. The product here needs no translation, so the library stays outside.

## Reading the source

```lean
inductive Form (α)  | atom | not | and | or | implies | always | eventually | leadsTo
structure Query     where at_ : Occurrence; written : Expr          -- of `properties`, in source order
inductive AskedT    | selected (parts : List Part) | constrained | reduced | unfair (why) | unsupported (why)
structure Clause    where strong : Bool; act : Nat
structure Fairness  where table : Prog; clauses : List Clause
structure JudgedT   where at_ : Occurrence; table : Prog; form : Form Nat
structure TemporalContext where
  refined : RefineContext; fairness : Fairness; standings : List (Occurrence × AskedT); judged : List JudgedT
def readT (g : Graph) (m : String) : Except Refusal TemporalContext
```

- `Occurrence` is that of 12R: the position of the setting in the model and in its list, from 0.
- `readT_parts`: `c.refined` is what `readR g m .finite` gives. `safeR_of_safeT` is the projection.
- `attachedT`: every entry has one standing, in its order. The judged ones are the selected ones, and each has the
  formula that its entry says, read in the one environment of the model, under the fairness that the model sets.
- `parts` says what the engine calls each conjunct: `initial`, `invariant` or `live`. `Form.sat_conjuncts`: a
  property holds if all of them do.

What stays open, and why:

| Form | Standing |
| --- | --- |
| A predicate of a step, a binder, a clause within a formula, a formula that refers to itself | `unsupported`. The others are judged. |
| A binder, `changes:`, a closure or an action with arguments in the fairness | `unfair`, for every property |
| `constraints`, `step_constraints` | `constrained` |
| `symmetry` | `reduced` |
| Operators of the past or of branching time | The v1.1 linker refuses the file (`unresolved name once`). |
| An entry that is listed twice, a bare predicate, a setting that is no list | The v1.0 plan refuses the model. |

## Behaviors

```lean
def Program.Moves (p) (v w : V) : Prop := w = v ∨ w ∈ p.edges v
def Program.Behaves (p) (σ : Nat → V) : Prop := σ 0 ∈ p.starts ∧ ∀ n, p.Moves (σ n) (σ (n + 1))
def Fairness.Disabled (f) (k : Clause) (v : V) : Prop     -- the action gives no state but v
def Fairness.Takes (f) (k : Clause) (v w : V) : Prop      -- the action gives w from v, and w ≠ v
def Fairness.Fair (f) (σ : Nat → V) : Prop                -- every clause
structure TemporalContext.Holds (c) (j : JudgedT) : Prop where
  answers : ∀ v, Reached c.base v → c.Answers j v
  closed  : ∀ v, Reached c.base v → c.Continues v
  sat     : ∀ σ, c.base.Behaves σ → c.fairness.Fair σ → j.Sat σ
```

- Every state may stutter, also one with successors.
- An action is enabled by its results, also if `next` does not have them. It is taken by the pair of states, whatever
  action made the step.
- A fault or a gap of a predicate or an action, in any branch and at any reachable state, leaves the property
  without a proof. A lasso through such a state is no witness.
- `closed` is RFD 0006: a fair behavior goes on from every reachable state. One from the start is not enough.
- `Refutes c j σ` does not ask for `closed`. Nothing else fails on the behavior: no state, step property or
  refinement.

## Certificates

```lean
structure Loop (α) where stem : List α; head : α; tail : List α           -- first state first, never empty
inductive Ending | stutters | back (to : Nat)
def Loop.of (states : List α) (e : Ending) : Option (Loop α)              -- none if `to` is outside
structure Proof where ways : Map Way; nodes : Nodes; arcs : List Arc; empty : Empty
```

- A lasso is the trace of the engine in its order. `back to` is `Ending::Back.to`, counted from 0, and `stutters` is the
  last state forever. The JSON of the engine gives both as `back_to`: the last place is a stutter.
- `refutes` computes the truth of each subformula at each place, by recursion on the stem, with all and any on the
  loop. The closing step is one of the steps, for `next` and for the fairness.
- `ways` gives each state a fair loop, or a step to a state that is nearer to one.
- The nodes of the product are a state and a guess for each `always` in the formula. The kernel computes the arcs and
  their marks. `empty` then says why no run stays: no mark that must recur (`often`), a cut that no arc leaves
  (`split`), or a strong condition without its second mark (`strong`). `strong` does not give up the component: the
  arcs where the action is enabled go, and the rest needs a proof again.
- The search has no proof for a model that fails otherwise, that has more states than its limit, or whose fairness
  is not closed. It then writes none and exits with 1.

The product has up to `2^n` guesses for `n` temporal operators at each state. The targets have one, and the largest
control has 28 nodes. Larger models have not been measured.

## The claim

```lean
inductive Outcome
  | states (out : RefineStatementV11.Outcome) | holds (ks : List Occurrence) | refuted (k : Occurrence) (l : Loop V)
def Claim (g m) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
  (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
  (out : Outcome) : Prop
```

- `properties_retained`: `properties@i` is an omission exactly as long as an entry of it is open.
- `fairness_retained`: `fairness@j` is one as long as a property or a refinement is open, or if there is no property.
- `expect_retained`, `others_retained`: every other setting stays as in `RefineStatementV11`.
- `claim_states`: an outcome about the states, steps or refinements is the older claim, with the same scope. `states_open`:
  such a claim is never `Full` for a model with a property.
- `claim_below`: `holds` gives the older safe claim. `open_refuted`: `refuted` leaves every other property and every
  refinement open, and says nothing of the states.
- `claim_exclusive`: no property holds in one claim and fails in another.

## For 14C: certificates and the CLI

1. Read with `readT g m`. `readT_of` builds it from `readR` and `answers`, if the two are proved apart.
2. A failure: take the trace of the engine forward, with `back_to`, make the lasso with `Loop.of`, and prove
   `violationT bound (kernel_rfl% : brokenT c k l = true)`. Do not use `V11Witness.engineTrace`, which reverses. `run.py`
   does this for the engine's lassos of `cases.spock`.
3. A property that holds: `closedT` for a model without step properties. With them, or for several properties, start from
   the `SafeR` proof with `(safeT_nil bound).mpr` and add each one with `holdsT`.
4. The claim: `TemporalStatementV11.claim (kernel_rfl% : describes .. = true) proof`, whose pending list is
   `pendingOf g m out`.
5. `V11TemporalSearch.mainT` prints one line for each property and writes the certificate. Its lines are `holds`,
   `refuted`, `undefined`, `unclosed`, `failed`, and `older` if a state, a step or a refinement fails first.
6. An engine error of kind `Fairness` withholds every `holds`. A violation that was found before it stands.
7. Name a property by its occurrence. The engine gives its text, and only for the first one that fails.

14C has done all of this: see [TASKS_W14C.md](../cli/TASKS_W14C.md). `p1.py` has `p1_temporal.json`, `controls.py` allows
`V11Temporal` for this statement, and `V11TemporalSearch` is in `searchModules` of `V11Audit.lean`. Four names of this lane
changed when it met the others, and nothing else did: `Asked` is `AskedT` (`V11Assume` has an `Asked`), `Judged` is `JudgedT`
and `judgedOf` is `judgedOfT` (`v11_sym` has both), and `follows` of the product is `carries` (`V11Span` has a `follows`).

## Where the engine differs

- It asks for a fair behavior from every state only if a part is `live`. Here every property needs one, so an
  invariant of `trapped_invariant` stays open. `RefineStatementV11` can still have it as an invariant of the model.
- For an initial or an invariant part it shows the shortest path to the bad state. Here the witness is a whole fair
  behavior.
- It judges most of the open forms above. It refuses liveness under a symmetry.
- It reports the first property that fails. Here each has its own outcome.
