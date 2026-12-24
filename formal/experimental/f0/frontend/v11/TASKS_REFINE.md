# Refinement maps: the interface of 12R

`refines = [spec via map]` was a request that every v1.1 claim left open. This lane judges it. Nothing of
11B changes: `readS`, `StepStatementV11` and the pending list of the loader are used as they stand.

| File | What it is |
| --- | --- |
| `V11Refine.lean` | The requests, the obligations, the witness, and what they mean. Part of the statement. |
| `../statement_v11/RefineStatementV11.lean` | The claim. Its files are listed in `p1_refine.json`, unsigned. |
| `V11RefineCert.lean` | Boolean checks for the kernel, with their soundness. |
| `V11RefineQuote.lean` | `refine%` and `refineStates%`, which write a context as a literal. |
| `V11RefineSearch.lean` | Untrusted search. No proof may import it. |
| `V11RefineTargets.lean`, `V11RefineControls.lean` | The three corpus models, and the controls. |

```
cd controls/refine
just build BUILD LEAN
just controls BUILD OUT LEAN DUMP [SPOCK]
just p1 BUILD
```

## Reading the source

```lean
structure Occurrence where position index : Nat          -- of the setting in the model, and in its list, from 0
structure Request                                        -- at_, written, pending, target, init, next, four files
def requests (g : Graph) (m : String) : Except String (List Request)

inductive Route    | finite | states
inductive Standing | selected | fair | unsupported (why : Gap) | unasked
structure Refined where at_ : Occurrence; table : Prog; map init next image : Nat
structure RefineContext where
  steps : StepContext; standings : List (Occurrence × Standing); refined : List Refined
def readR (g : Graph) (m : String) (route : Route) : Except Refusal RefineContext
```

- An `Occurrence` identifies a request. A name does not: the same request may be listed twice.
- `requests_pending`: the requests are `plan.pending`, all of them and in its order, at the places 0, 1, 2 and
  so on. `requests_distinct`: no two have the same occurrence.
- `attachedR`: each request has one standing, the judged ones are the selected ones, and each runs the map and
  the actions that its request names, compiled in the environment of the model. `Reads.unique` says that there
  is one such environment, so it is that of the states, the constraints and the step properties.
- Of the target only the spec's `init` and `next` are compiled. Its models are not read.
- A map or a spec with a wrong owner, type or signature refuses the model. A spec's action that the elaborator
  has no meaning for is `unsupported`, and the other requests are still judged. A map without a meaning refuses
  the model already in `readC`.
- `fairness = []` is no fairness. Any other `fairness` makes the request `fair`, which leaves it open.

## Obligations

```lean
def Refined.look  (r : Refined) (v : V) : Res (V × List V)   -- the image, and every step of the spec from it
def Refined.opens (r : Refined) (v : V) : Res Bool           -- the image is a start of the spec
def Refined.moves (r : Refined) (e : Edge) : Res Bool        -- the images are equal, or a step of the spec
structure Refined.Holds (r : Refined) (s : StepContext) : Prop where
  starts : ∀ v ∈ s.context.base.starts, r.opens v = .ok true
  states : ∀ v, s.context.Within v → ∃ seen, r.look v = .ok seen
  steps  : ∀ e, s.Takes e → r.moves e = .ok true
def RefineContext.Safe (c) : Prop := c.steps.Safe ∧ ∀ r ∈ c.refined, r.Holds c.steps
```

A fault or a gap in any branch of the spec is no answer, also beside a branch that matches. An empty list of
steps is an answer. `starts` is about every raw start and `Takes` about every raw step, so a constraint hides
neither. `Refined.Holds.image` says what it comes to: every state within the constraints maps to a state that
the spec reaches. `RefineContext.inhabited`: a safe model has such a state.

## The witness

```lean
inductive RefineFailure | start (at_ : Occurrence) | step (at_ : Occurrence)
def RefineContext.Violation (c) (tr : List V) (f : RefineFailure) : Prop     -- last state first
```

- `BadStart`: the trace is one raw start. The constraints answer there and may exclude it, no invariant fails,
  and its image is no start of the spec.
- `BadStep`: a clean, admitted trace on which nothing fails, and one more raw step. The constraints answer on
  it and may exclude its target, no invariant fails there and no step property on the step, and the step is
  none that the request allows.
- The failure is that of the first request that says no, and every selected request has an answer
  (`firstOpen_some`). `Violation.named`: no other occurrence fits the same trace.
- `exclusiveR`, `exclusiveR_step`, `exclusiveR_state`: no safe model has a failure of any of the three kinds.

## The claim

```lean
def Claim (g m) (route : Route) (scope : Scope) (constraints : List Setting) (properties : Option Listing)
  (requests : List (Occurrence × Standing)) (pending : List Request) (out : Outcome) : Prop
```

`Outcome` has the three outcomes of `StepStatementV11`, by `lift`, and `refinementViolation tr f`.

| Outcome | What stays pending |
| --- | --- |
| `safe` | the requests that are not selected (`open_safe`) |
| `refinementViolation tr f` | every request but the one that `f` names (`open_failed`) |
| `violation`, `stepViolation` | every request (`open_lifted`) |

- `refines_retained`: `refines@i` is an omission exactly as long as a request of that setting is pending.
  `accounted`: nothing else that `StepStatementV11` omits is missing.
- `recover_full`: `Full` means that nothing is pending. `full_safe`: if it is safe too, every request is selected.
- `claim_fixed`: the scope and the lists are functions of the source, the route and the outcome.
- `claim_free`: without requests, a claim is one of `StepStatementV11` and the other way round.
- `claim_steps`: a claim about the states or the steps gives the older one, with its omissions.
- The route is a part of the claim. A `states` claim calls every request `unasked` and is no substitute for a
  `finite` one: it does not contradict a `refinementViolation`.

## For 12A: symbolic induction

Use `.states`. `claim_states` turns a claim of `StepStatementV11` into one of this statement and back, with the
same scope and outcome, given `requests g m = .ok qs`. All requests stay pending.
To judge a request by an invariant, `Refined.holds_within` takes it in place of a state set.

## For 12C: certificates and the CLI

1. Read with `readR g m .finite`. `readR_of` builds it from `readS` and `placed`, if the two are proved apart.
2. A safe model: `safeR bound steps inside first body`. `steps` is the proof of `SafeS` as it is, `inside` comes
   from `insideC` or `inside`, `first : opensAll c = true`, and `body : Refines c all all` splits over subtrees
   with `Refines.node`. `closedR` does it all for a model without constraints and step properties.
3. A failure: `violationR bound (kernel_rfl% : brokenR c tr f = true)`.
4. The claim: `RefineStatementV11.claim (kernel_rfl% : describes .. = true) proof`, whose pending list is
   `pendingOf g m route out`.
5. `V11RefineSearch.mainR` finds the state set or the trace in the order of the engine. A trace is written as a
   certificate without a failure, and the failure is on the printed line.
6. Report a request by its occurrence and its standing. Do not report `safe` without the pending ones.

At integration, add `RefineStatementV11` and `p1_refine.json` to `LISTS` in `p1.py`, and `V11Refine` to the
modules that `controls.py` allows for this statement. Until then `controls/refine` checks both.

## Where the engine differs

- It checks the fairness of a spec. Here such a request is pending.
- It has no budget for sets and binders. Here those are a gap or `unsupported`.
- It accepts `refines = []`. The v1.0 plan refuses it.
- It names a failing request by its text. Two equal requests differ here.
