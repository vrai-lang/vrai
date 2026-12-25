# Fair refinements and the binders of a fairness: the interface of 15T

A `refines` entry whose spec states a `fairness` was open in every v1.1 claim, and a binder in a fairness left the
whole fairness without a meaning. This lane judges both, for finite models without constraints and without a
symmetry. Nothing of 12R or 14T changes: `readR`, `readT`, their statements and the pinned inputs are used as they
stand.

| File | What it is |
| --- | --- |
| `V11FairRefine.lean` | The reader `readF`, the expansion of binders, and what a fair request owes. Part of the statement. |
| `../statement_v11/FairRefineStatementV11.lean` | The claim. Its files are listed in `p1_fair_refine.json`, unsigned. |
| `V11FairRefineCert.lean` | Boolean checks for the kernel, with their soundness. |
| `V11FairRefineQuote.lean` | `fair%`, `fairLasso%`, `fairProof%`, `fairTrace%`: literals from a graph and a certificate. |
| `V11FairRefineSearch.lean` | Untrusted search. No proof may import it. |
| `V11FairRefineTargets.lean`, `V11FairRefineControls.lean` | `par_reach::mc`, and the controls. |
| `controls/fair_refine/` | The sources of the controls, the runner and its `justfile`. |

```
cd controls/fair_refine
just build BUILD LEAN
just controls BUILD OUT LEAN DUMP [SPOCK]
just p1 BUILD
just pins BASE
```

## Status

| Model | Claim |
| --- | --- |
| `par_reach::mc` | `holds [] [⟨11, 0⟩]`, **`Full`**: 393 states (exactly the reachable ones), two instances of `all p: Proc { weakly_fair(..) }`, and the goal `weakly_fair(State::next)` of `reachable.spock` |

It is the only corpus model that this lane has judged, and there is no census of the others. The search takes some
seconds and the kernel about five minutes, in one file. The slowest checks are the steps of the refinement and the
stations, about a minute each.

## Binders

```lean
structure Family    where strong : Bool; names : List String; domains : List Core; body : Act   -- one written clause
inductive Valued    (t) : List Core → List V → List V → Prop          -- one value of each domain, read in order
structure Instance  where at_ : Occurrence; strong : Bool; names : List String; values : List V
structure Expansion where table : Prog; first : Nat; written : List Occurrence; instances : List Instance
def Expansion.fairness (x) : Fairness                                 -- 14T's, one clause for each instance
def Expansion.vacant (x) : List Occurrence                            -- the clauses without an instance
```

- `expand_mem`: the expansion has exactly the values that `Valued` allows, each domain read under the binders before
  it. `expand_once`: each once, if no domain repeats a value.
- `expansion_exact`: the expanded fairness is fair on a behavior exactly if every written clause is kept for every
  choice of values. The source action runs with those values as its arguments.
- `families_plain`: a fairness that 14T reads is read here as the same clauses.
- An instance has the place of its clause (after nested lists and named fairness are flattened, from 0), the names of
  its binders and their values, outermost first.
- A domain that faults for any value, or that has no finite list, refuses the whole fairness. Nothing is cut off.
- As in the engine, a binder is a name and not a pattern, a named fairness does not see the binders around it, and a
  closure's parameter hides a binder of the same name.

## Requests

```lean
inductive Owed | plain (s : Standing) | selected (goals : List Instance) | vacant (ks) | constrained | reduced
               | unfair (why) | unsupported (why)
structure FairRefined where refined : Refined; goals : Expansion
structure FairContext where
  base : RefineContext; model : Expansion; standings : List (Occurrence × Owed)
  all : List Refined; judged : List FairRefined
def readF (g : Graph) (m : String) : Except Refusal FairContext
```

`base` is what `readR g m .finite` gives (`readF_parts`). `attachedF`: every request of the source has one standing, in
its order, and a judged one runs the map and the actions of `entryPoints`, linked from `rootsOf`, with the fairness that
its own spec sets, read on the states of that spec.

| Form | Standing |
| --- | --- |
| A clause of the spec whose binders range over nothing | `vacant`. The request stays open, although its other clauses may hold. |
| `changes:`, a faulting or endless domain, a pattern as a binder, in the spec | `unsupported`, for that request |
| The same in the model | `unfair`, for every fair request |
| `constraints`, `step_constraints` / `symmetry` | `constrained` / `reduced` |

```lean
structure FairContext.Holds (c) (f : FairRefined) : Prop where
  safety  : f.refined.Holds c.base.steps
  actions : ∀ v, Reached c.program v → c.model.fairness.Answers v
  goals   : ∀ v, Reached c.program v → ∃ a, f.refined.imageOf v = .ok a ∧ f.goals.fairness.Answers a
  closed  : ∀ v, Reached c.program v → c.temporal.Continues v
  keeps   : ∀ σ, c.program.Behaves σ → c.model.fairness.Fair σ → ∀ τ, f.refined.Follows σ τ → f.goals.fairness.Fair τ
```

- The fairness of the spec is what `keeps` concludes, and no hypothesis. An action of the spec is enabled at an image if
  it gives another state there, and taken by the exact pair of images. A step of the model may leave the image as it is.
- `FairContext.Holds.behaves`: every fair behavior of the model is, seen through the map, a fair behavior of the spec.
  `FairContext.Holds.through`: there is one through every reachable state.
- `Refutes`: a fair behavior whose image breaks one instance. Nothing else fails on it, no start or step of any judged
  request either. It does not ask for `closed`.

## Certificates

`FairProof` has for each state its image, its steps and what each clause of the model gives (`stations`), for each image
what each clause of the spec gives (`images`), 14T's `ways`, and for each goal a graph with 14T's `Empty`. The graph of a
goal has the steps, stutters too, that do not take its action, and for a weak goal only those from images where it is
enabled. A strong goal adds the condition that it is enabled again and again. `keeps_of`: a behavior that breaks the
goal would stay on that graph from some point on, and `Empty.sound` says that none does which is fair.

| Theorem | Use |
| --- | --- |
| `violationF bound (_ : brokenF c k i l = true)` | A lasso breaks instance `i` of request `k`. The closing step counts. |
| `unsafeF bound (_ : brokenR c.whole tr f = true)` | A start or a step of a judged request fails, a fair one too. |
| `closedF`, then `moreF` | One request holds, then more on the same tree, without step properties. |
| `holdsF`, `safety_all` | The same from a proof of `SafeS`, for a model with step properties. |
| `provesF_of` | The checks of `provesF` one at a time, for a large model. |
| `unclosedF`, `unjudgedF`, `silentF` | No verdict: not machine closed, not judged, refused. |

## The claim

```lean
inductive Outcome
  | older (out : TemporalStatementV11.Outcome) | holds (ps ks : List Occurrence)
  | refuted (k : Occurrence) (i : Nat) (l : Loop V) | violation (trace : List V) (failure : RefineFailure)
structure Fairs where owed : List (Occurrence × Owed); model : List Instance; vacant : List Occurrence
```

- `claim_older`: an older outcome is exactly 14T's claim, with the same scope. Nothing is promoted.
- `claim_below`: `holds ps ks` gives 14T's `holds ps`, which leaves the fair requests open.
- `refines_retained`: `refines@i` is an omission exactly as long as a request of it is open.
- `fairness_retained`: `fairness@j` is one as long as a property or a request is open. Without a property it also is if no
  outcome was about it, or if a clause of the model is vacant.
- `claim_exclusive`, `claim_exclusive_unsafe`, `claim_exclusive_older`: no request holds in one claim and fails in another.
- `recover_full`, `full_holds`: a `Full` claim leaves nothing open.

## Where the engine differs

- A clause without an instance holds for the engine (`nothing_goal`). Here it covers nothing.
- It judges `changes:` and constrained models. It refuses liveness under a symmetry.
- It reports the first failure and names the request, not the instance. Here each request has its own outcome.
- `violation` for a wrong start is a `property` without a loop there, and for a wrong step a `step_property`.

## Limits

- **Properties under a fairness with binders stay `unfair`.** They are 14T's, whose reader is pinned and unchanged. So a
  model with such a fairness and a property cannot be `Full` yet. `Expansion.fairness` is a `Fairness` as 14T has it, and
  `families_plain` relates the two readers, so a later statement can use it.
- The search needs the whole state set, up to its limit, and proves nothing about a model that is not machine closed.
- `refines = []` (named in #664) is still refused by the pinned loader.

## At integration

Add `FairRefineStatementV11` and `p1_fair_refine.json` to `LISTS` in `p1.py`, `V11FairRefine` to the modules that
`controls.py` allows for this statement, and `V11FairRefineSearch` to `searchModules` in `V11Audit.lean`. The audit catches
it now only through `V11TemporalSearch` and `V11Search`, which it imports. Until then `controls/fair_refine` checks all
three. Its runner takes `lean` and `audit` from `controls/temporal/run.py`.
