# Effects through F0029: pilot design

Pilot for carrying effect models through F0029 evidence, toward
[#521](https://github.com/vrai-lang/vrai/issues/521). The cohort is four effect selections
from the [#586](https://github.com/vrai-lang/vrai/issues/586) inventory, all outside the
current finite graduation fragment: `two_counters.m`, `init_order.m`, and `keyed_log.mem` and
`keyed_log.tail` (all in `spock/examples/effects`). The graduation cohort and its acceptance
are unchanged.

## What exists

| Piece | Where | What it gives the pilot |
| --- | --- | --- |
| Effect signatures, handlers, contracts | `formal/Composed/Composed/Effects.lean` | `Handler`, `Refines`, `runL_sim`: a handler is an `Act` program per operation |
| Per-key instances | `formal/Composed/Composed/EffectKeyed.lean` | `Lens.key`, `Handler.keyed`, `keyed_frame`, `hsim_keyed`, `keyed_driver_accepted` |
| Handler substitution | `formal/Composed/Composed/EffectSubst.lean` | `EModel`, `behaviour_subst`, `obs_subst_safety`, `errFree_subst` under a simulation `R` |
| Hand port of a Spock effect model | `formal/Composed/Composed/Examples/TokenRing.lean` | Mutual exclusion proved once against the network contract, for three handlers. Not generated from or checked against the source |
| Handle discipline (opacity, linearity) | `formal/Discipline`, `formal/Pipeline/Pipeline/Surface/Handles.lean` | One live handle per state. `elabFx` refuses two interface fields and `Map<K, I>` |
| Interface resolution | `formal/Surface/Surface/Effects.lean`, `Check/Model.lean:1390-1413` | The checker replaces each bound interface by its handler, as Rust's `lower.rs` does; `St.effects` records the bindings when recording |

## What Rust reports

Rust resolves `type Counter = Cell` by substitution before checking, so a handle is the
handler's value and a state is the substituted record (`left: Cell { n }`). The reports have
no instance identity beyond field names in trace lines (`left.add`).

| Selection | Outcome | Distinct | Generated |
| --- | --- | --- | --- |
| `two_counters.m` | ok | 625 | 3751 |
| `init_order.m` | ok | 625 | 3751 |
| `keyed_log.mem` | ok | 103 | 299 |
| `keyed_log.tail` | ok | 83 | 259 |

None of the four selects a request, so each claim is "no fault, every generated check holds".

## Where F0029 stands

F0029's assembly requires `st.effects = []` (`InstanceAssembly.lean`), and the independent
semantics has a gap at an `effect` declaration (`load` gives `gap frame declaration` on all
four). So today an effect model reaches neither side. The checker's plain path already
resolves interfaces, so F0029's typed model of an effect selection would be the substituted
plain model, with the effect structure erased.

## What the evidence must carry

1. **Binding.** Each interface, its handler, and the model setting that binds them, by span.
   It must be checked against the checker's `St.effects` and the source.
2. **Instance inventory.** Every instance position in the state type, as a path: a field
   (`left`, `right`) or a keyed family (`cells[k]` for `k : Node`), with its interface.
   `two_counters` has two fields and one keyed family. `keyed_log` has one keyed family.
3. **Operation sites.** For each action, each operation, by receiver path, operation and the
   path its returned instance goes back to. Handle confusion is a site whose result goes back
   to another path. Linearity is what makes the substituted reading the effect reading, so
   the sites must satisfy the discipline, extended from one live handle to one per path.
4. **Rows.** Unchanged: substituted values, as Rust reports them. A state's projection to
   (protocol fields, instance map) is what handler substitution reasons about. It is computed
   from the inventory, not supplied.
5. **Substitution.** For a second handler, a simulation `R` between the two handler states
   and its check on each operation. `R` must hold at `new` (`NewSim` in TokenRing). With it,
   `obs_subst_safety` and `keyed_driver_accepted` carry safety of the protocol fields.

## Smallest end-to-end target

`two_counters.m`:

1. **Independent semantics.** Add an effect fragment of its own to `formal/experimental/semantics`:
   - read `effect` declarations and the model's `type I = H`;
   - dispatch `I::new()` and an operation on an `any I` value to `H`'s implementation;
   - keep instances as handler values.
   This is written from the source rule, not by reusing `Surface.Effects`.
2. **Closure.** A closure of 625 states, with `Safe` by `checkSafe`, matching Rust's count.
3. **Init order.** `init_order.m` has the same start states, and so the same closure.
4. **Instance inventory and sites.** Checked on the graph, with a soundness lemma: an
   operation at one path leaves every other path's instance unchanged (`keyed_frame` read at
   the source level).

Controls:

- **Handle confusion.** `bump_left` stores the result in `right`, or `bump_cell` updates key
  `k + 1`. Rust and the semantics must give a different state count, or a planted invariant
  must fail.
- **Init-order swap.** `left` gets the operated instance. The start states must differ from
  `two_counters`.
- **Handler substitution.** `keyed_log` with an invariant on `seen` and `round`.
  - `mem` to `tail` under `R := tail.last = last(mem.entries)` preserves it.
  - A handler whose `last` always returns 0 fails `R`, and a planted invariant separates it.

Every control is first probed with `spock check --json`.

## Risks

- **Cost.** 625 states under `decide +kernel` has not been measured. If it is too slow, a
  `Node = 0..1` variant keeps the same structure with fewer states.
- **Scope of the proof.** The substitution theorem in Composed is about its `EModel`, not
  about the source semantics. Linking a source step to `EModel.step` for the cohort is the
  pilot's real question.
