# One path for handlers, generics and refinements: the interface of 15P

A model may have generic functions (13G), handlers (13H) and refinement maps (12R) at once. This lane connects the
three: `compose` takes the source to one ordinary graph, and `readR` reads that. Every place in a verdict is one of
the source. Where this file and item 5 of `TASKS_HANDLE.md` or item 9 of `TASKS_GENERIC.md` differ, this one holds.

| File | What it is |
| --- | --- |
| `V11Compose.lean` | `compose`, the account of entries and declarations, and the verdicts. Part of the statement. |
| `../statement_v11/ComposeStatementV11.lean` | `Claim`, unsigned. `p1_compose.json` lists its files. |
| `V11ComposeCert.lean` | `closes` and the other checks for the kernel, with their soundness. |
| `V11ComposeQuote.lean` | `composed%` and `composedContext%`, which write literals. |
| `V11ComposeSearch.lean` | Untrusted search. No proof may import it. |
| `V11ComposeTargets.lean`, `V11ComposeControls.lean` | The targets of 13H, 13G and 12R by this path, and the controls. |

```
cd controls/compose
just build BUILD LEAN
just controls BUILD OUT LEAN DUMP [SPOCK]
just p1 BUILD
```

SPOCK is the engine with `spock_types/experimental-upstream` (`just engine` in `controls/generic`).

## The path

```lean
structure Normal where generic : Specialize.Normal; handled : Option Handle.Normal
def compose (g : Graph) (m : String) : Except String Normal     -- "generics: .." or "handlers: .." if refused

structure BoundQ (g m) (route : Route) (scope : Coverage) (n : Normal) (c : RefineContext) : Prop where
  normal  : compose g m = .ok n
  read    : readR n.graph m route = .ok c
  scope   : n.scope c.steps.context.base.scope = some scope     -- in the places of the source
  places  : n.places c = true                                   -- so has every constraint, step setting and request
  commits : n.commits m c.steps.context = true
def SafeQ, ViolationQ, SilentQ                                  -- Failed is .state, .step or .refinement
```

`Specialize.specialize` runs first and `Handle.normalize` second, if anything is left that only it reads. A refusal
ends the path (`compose_generics`, `compose_handlers`). No reader that asks for less is tried.

The first pass leaves effects alone: the effect, the state with `any I`, a model with `type I = H;` and every spec are
equal afterwards, and `impl I for H` differs in bodies at most (`effects_kept`). To find the types of locals it reads
a view with the handlers in place. No declaration of that view gets into the graph.

## What is proved for every model

- `conserved`: an entry of the source is a binding that was used, at its place, or it is read at exactly one place.
  The entries that are read are unchanged and in their order. `declared` says the same of the declarations, with the
  `kept` of 13G, and only effects go in the second pass.
- `setting_source`, `scope_source`, `request_source`: a constraint, a step setting or an omission is the setting of
  that name at that entry, and a request has the spec, the map and the span that are written there.
  `position_inj` and `request_inj`: no two share a place.
- `safeQ_normal`, `violationQ_normal`: the verdicts are those of `readR` on the normal form. `exclusiveQ`: a model
  has one of them at most. `safeQ_plain` and `claim_plain`: where no pass has anything to do, they are those of the
  source. `compose_handled` and `compose_specialized`: with one feature only, the normal form is that of its lane.
- `BoundQ.committed`: nothing after an operation disables the step, as in 13H.

`Claim g m route idle bindings scope constraints properties requests pending outcome` lists what the passes used up as
well: the bindings with their places, and the generic functions that no call asks for. `claim_fixed`,
`claim_exclusive`, `claim_entries`, `claim_requests`, `open_safe` and `full_safe` are its laws.

## What else changed

- **The second state** (`#661`). `fn p(self, next: State) -> Bool` may take it if a model of the file lists `p` in
  `step_properties` or `step_constraints`. `next` is as opaque as `self`: ordinary fields and functions, and nothing
  else. Another name for it, a comparison of handlers, a field of one, `enabled(next.a())` and passing it on are
  refused. Any other function of two states is refused as before, by Rust only if something reaches it.
  In Rust this is `second_state` in `effects/typed.rs`, and one exemption in `check_carriers` of `effects/mod.rs`,
  which refused the parameter before `typed.rs` saw it.
- **Local specs beside handlers.** `Handle.normalize` accepts `refines` if each spec is in the same file, and neither
  the spec nor its state names a handler. A map is checked like any function of the state.
- **`impl I for H` that a model does not bind** loses its effect too, if `H` implements one effect only. The linker
  that reads specs has no reading for it. No step reaches it.
- **`refines = []`** is a checked setting at its place that asks for nothing. It replaces an inherited list. Two
  settings are refused still, also if both are empty.

## Controls

`mail.spock` has all features in one file and `plain.spock` has generics and specs with inherited models. Together
with the targets that is 22 models, each compared with the engine. 39 changes of a source follow, each with a proof of
what it has then: maps, callbacks and what they capture, stale receivers, pairs, the order of an operation and a guard,
places, lists of requests, and the second state.

## For the next lane

1. Read with `compose` and `readR n.graph m route`, prove `BoundQ` with five `kernel_rfl%`, and then use `safeQ`,
   `stateQ`, `stepQ` or `refinementQ`. The last one takes the failure at its place in the normal form and in the source.
2. For a claim, prove `RefineStatementV11.Claim` of `n.graph` with `verdict_safe` and the like, and lift it with
   `ComposeStatementV11.claim`. `hgrClaim` and `failsClaim` in `V11ComposeControls` are the patterns.
3. Never report a place of `n.graph`. `n.setting`, `n.request` and `n.failure` map them, and `mainQ` prints them mapped.
4. `V11HandleSearch.mainH` and `SafeH` list step properties and leave them open. This path judges them.
5. An open request in `pending` has its text from the source in `written`. The functions beside it are those of the
   normal form.

## Open

- `V11Admit.lean` has changed, so `p1.json`, `p1_step.json` and `p1_refine.json` need new digests, and the row "the
  list is empty" of `controls/refine/run.py` still expects the old refusal. Its engine row already says `safe`.
- No verdict yet, though the engine has one: effects or handlers in several files (`token_ring`), a model with a base
  and handlers, a map or an invariant that compares handlers, a spec whose own steps have effects, a closure that
  escapes, and a function of two states that no setting lists.
- Fairness of a refined spec stays open, as in 12R.
