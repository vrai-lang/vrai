# Properties and fair requests under one fairness: the interface of 16T

A fairness with a binder left every property of a model `unfair`, and a clause with `changes:` left everything open.
This lane reads the fairness of a model once, binders and views included, and judges every property and every fair
request by the same instances, for finite models without constraints and without a symmetry.
`readR`, `readT` and `readF` keep their meanings. The finite formula reader now lives beside
the domain expansion in `V11FairRefine`, shared with `V11Two` and the constrained reader.

| File | What it is |
| --- | --- |
| `V11Behavior.lean` | The reader `readB`, the views, and what holds and fails. Part of the statement. |
| `../statement_v11/BehaviorStatementV11.lean` | The claim. Its files are listed in `p1_behavior.json`, unsigned. |
| `V11BehaviorAgree.lean` | Agreement with `readT` and `readF`. No claim depends on it. |
| `V11BehaviorCert.lean` | What the kernel checks, by the checks of 14T and 15T, with the soundness. |
| `V11BehaviorQuote.lean` | `behavior%`. The certificates are `proof%`, `lasso%`, `fairProof%`, `fairLasso%`, `fairTrace%`. |
| `V11BehaviorSearch.lean` | Untrusted search. No proof may import it. |
| `V11BehaviorTargets.lean`, `V11BehaviorControls.lean` | The corpus models, and the controls. |
| `controls/behavior/` | The sources of the controls, the runner and its `justfile`. |

```
cd controls/behavior
just build BUILD LEAN
just controls BUILD OUT LEAN DUMP [SPOCK]
just p1 BUILD
just pins BASE
```

## Status

| Model | States | Claim |
| --- | --- | --- |
| `prisoner::solo` | 2 | `holds [⟨5, 0⟩] []`, **`Full`** |
| `prisoner::solo_light_unknown` | 4 | the same |
| `prisoner::three` | 16 | the same |
| `prisoner::three_light_unknown` | 62 | the same |
| `prisoners::four` | 214 | `holds [⟨6, 0⟩] []`, **`Full`** |
| `tide_ferry::recurring_windows`, `consensus::live` | 3, 4 | `Full`, as in 14T |
| `tide_ferry::windows_missed` | 3 | `refuted ⟨3, 0⟩`, and `expect` stays, as in 14T |
| `par_reach::mc` | 393 | `holds [] [⟨11, 0⟩]`, `Full`, as in 15T |

The first five are new. Each set of states of these is exactly the reachable one. `token_ring::live` waits for the
handoff of 16P, and there is no census of the other models. The kernel takes about 50 seconds for `prisoners::four`, and
about five minutes for the whole file.

## One reading

```lean
structure Reading where expansion : Expansion; views : List Occurrence      -- 15T's expansion, and the clauses with a view
def readingOf (env) (defs) (state : Nat) (set) : M Reading                  -- for a model and for a spec
structure BehaviorContext where
  refined : RefineContext; model : Reading
  asks : List (Occurrence × Asked); judged : List Judged                    -- the properties
  owes : List (Occurrence × Owed); all : List Refined; goals : List Goal    -- the requests
def readB (g : Graph) (m : String) : Except Refusal BehaviorContext
def BehaviorContext.temporal (c) : TemporalContext                          -- both have c.model.expansion
def BehaviorContext.fair (c) : FairContext
```

- The fairness is read if a property **or** a fair request needs it. 15T's reader gives `.none` for a model without a fair
  request, so its result is not used for properties.
- `attachedB`: every property and every request of the source has one standing, in its order. All that are judged have the
  one fairness that the model sets (`Sets`), a property as its formula and a request with its own spec.
- `reading_exact`: that fairness is fair on a behavior exactly if every written clause is kept for every choice of values,
  with its view if it has one.
- A clause without an instance is listed in `model.expansion.vacant`. One of a spec leaves its request `vacant`.

## Views

`weakly_fair(action, changes: fn(s: State) { view })`, in either order. The view is a function of its own in the table, so it
sees the state and no binder. For a spec it reads the image.

- `watch_changes`: the results that count are the exact results of the action, with their order, whose view differs from
  that of the present state. So the clause is enabled if there is one, and taken by a step to exactly that state.
- **It has a value only if the view has one at the state and at every result of the action**, also at one that no step of the
  model goes to. A fault and a gap are kept apart, and neither is a view that does not change.
- `BehaviorContext.Sees`, `Goal.Sees`: in a model with a view a failure asks for this at every reachable state too. So
  `unseenB`: if a view has no meaning at one of them, nothing holds and nothing fails, on any lasso. Without a view a
  failure asks for what it did before.

| Form | Standing |
| --- | --- |
| A view that is no `fn` closure of one state, reads a binder, or is there twice; another label | `unfair`, or `unsupported` in a spec |
| A closure with a result type | refused by the pinned loader |
| A view that faults, or is past the budget | selected, without a verdict (`undefined` in the search) |

## Agreement

- `reading_plain`: what 15T reads is read here as the same expansion, table and all. `agreeF`: for a model where 15T judges
  a request, its `SafeF` and `SafeB` with no property are the same.
- `reading_older`: what 14T reads is read here as the same clauses. The table is longer and the actions have three steps
  of fuel less. `interp_below`: more fuel and a longer table change no answer. `agreeT`: if the actions of the fairness need
  none of the last three of its steps at the reachable states (`Fairness.settled`, which the kernel evaluates), `SafeT`
  and `ViolationT` agree with `SafeB` and `ViolationB` at every position judged by 14T.
- `V11BehaviorTargets` gets the older theorems of the three retained sources back from the new ones by these two.

## Certificates

| Theorem | Use |
| --- | --- |
| `closedB` | The states, and the starts and the steps of every request, for a model without step properties. |
| `baseB` | The same from a proof of `SafeS`. |
| `propertyB`, `requestB` | One more property, one more fair request, on the same tree: `proves c.temporal`, `provesF c.fair`. |
| `violationB bound sees (_ : brokenT c.temporal k l = true)` | A lasso breaks property `k`. The closing step counts. |
| `brokenB bound sees goal (_ : brokenG c k i l = true)` | A lasso breaks instance `i` of request `k`. |
| `seesB`, `goalSeesB` / `seesB_plain`, `goalSeesB_plain` | For the two above, with a view / without one. |
| `unsafeB` | A start or a step of a judged request fails. |
| `blindB`, `blindB_goal` | No verdict: a view without a meaning at a reachable state. |
| `unclosedB`, `unjudgedB`, `silentB` | No verdict: not machine closed, not judged, refused. |

What holds needs a fair behavior from every reachable state. A lasso does not.

## The claim

```lean
inductive Outcome
  | older (out : FairRefineStatementV11.Outcome) | holds (ps ks : List Occurrence)
  | refuted (k : Occurrence) (l : Loop V) | broken (k : Occurrence) (i : Nat) (l : Loop V)
  | violation (trace : List V) (failure : RefineFailure)
structure Lists where
  asked : List (Occurrence × Asked); owed : List (Occurrence × Owed)
  model : List Instance; vacant : List Occurrence; views : List Occurrence
```

- `claim_older`: an older outcome is exactly 15T's claim, with the same scope. Nothing is promoted.
- `claim_below`: `holds ps ks` gives 12R's `safe`, which leaves the fair requests open.
- `properties_retained`, `refines_retained`: a setting is an omission exactly as long as one of its entries is open.
- `fairness_retained`: `fairness` is one as long as a property or a request is open, if the outcome is not about the fair
  behaviors, **or if a clause of the model is vacant, with a property too**.
- `claim_exclusive`, `claim_exclusive_broken`, `claim_exclusive_unsafe`, `claim_exclusive_states`: never both.
- `recover_full`, `full_holds`: a `Full` claim leaves nothing open.

## Where the engine differs

- A view that faults only at a result after one that differs is not seen there (`view_faults_after`): the engine says `ok`.
  Here it is no verdict.
- It ignores the result type of a view.
- A clause without an instance holds for it (`nothing_model`, `nothing_goal`).
- It asks for no fair behavior if every property is an invariant (`trapped`), and judges constrained models.
- It reports the first failure. Here each property and each request has its own outcome.

## Limits

- Models with constraints or a symmetry, and branching, past and probability stay open here.
  The [constrained reader](../v11_confined/V11Confined.lean) handles models with constraints separately.
- For each property the older reader leaves open, this reader can instantiate nonempty finite
  `all` and `exists` in formulas over state predicates. An instance that reads two successive
  states requires the separate history semantics.
- A requested weak fairness clause can use state predicates when each changing result disables
  the action (`weakAtom_keeps`). A single weak clause for `next` also admits recurring departures
  from and returns to one start when every change away enables only changes back
  (`returningFormula_keeps`). A separate reading covers finishing actions
  (`finishingFormula_keeps`). A view or a vacant family in the request keeps it open.
- A view must be written as a closure whose parameter is a name. The engine takes a pattern as well.
- `agreeT` needs its hypothesis. An action that needs the last steps of the fuel has an answer in 14T and a gap here.
- The search needs the whole state set, up to its limit, and proves nothing about a model that is not machine closed.

## At integration

Add `BehaviorStatementV11` and `p1_behavior.json` to `LISTS` in `p1.py`, `V11Behavior` to the modules that `controls.py`
allows for this statement, and `V11BehaviorSearch` to `searchModules` in `V11Audit.lean`. The audit catches it now only
through `V11TemporalSearch` and `V11Search`, which it imports. Until then `controls/behavior` checks all three, and that no
module under the targets or the controls is a search. Its runner takes `lean` and `audit` from
`controls/temporal/run.py`.
