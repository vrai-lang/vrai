# Local handlers: the interface of 13H

`type Counter = Cell;` in a model puts a handler in the place of an effect. `readC` has no meaning for a source
with effects. This lane gives it one, for the effects of one file and without type parameters. Nothing of the
other v1.1 files changes: the normal form is an ordinary graph, and `readC` reads it as it reads any other.

| File | What it is |
| --- | --- |
| `V11Handle.lean` | The discipline of the source, and the substitution: `normalize`. |
| `V11HandleCommit.lean` | The check of the compiled actions: nothing after an operation disables the step. |
| `V11HandleRead.lean` | The relation of source and normal form, and the verdicts. With the two above, part of the statement. |
| `V11HandleCert.lean` | Boolean checks for the kernel, with their soundness. |
| `V11HandleQuote.lean` | `normal%`, `handled%` and `handledLimits%`, which write literals. |
| `V11HandleSearch.lean` | Untrusted search. No proof may import it. |
| `V11HandleTargets.lean`, `V11HandleControls.lean` | The four corpus models, and the controls. |

```
cd controls/handle
just build BUILD LEAN
just controls BUILD OUT LEAN DUMP [SPOCK]
```

## Targets

| Model | Verdict | States | Theorem |
| --- | --- | --- | --- |
| `init_order::m` | safe, `Full` | 625 | `initOrderSafe` |
| `two_counters::m` | safe, `Full` | 625 | `twoCountersSafe` |
| `keyed_log::mem` | safe, `Full` | 103 | `memSafe` |
| `keyed_log::tail` | safe, `Full` | 83 | `tailSafe` |
| `token_ring::{bag,fifo,lossy,live}` | none: "effects in several files" | | `ringBag` and so on |

They have no invariants, so `safe` says: no fault, no value outside its type, and no deadlock where the model
asks for that. `V11HandleTargets` proves what the operations do beside it. `initOrderTwins` says that the first
two are one model: the same starts, the same reached states, and the same successors in the same order.

## Reading the source

```lean
structure Binding where effect handler : String; position : Nat      -- of the entry in the model, from 0
structure Normal where
  path owner init : String; bindings : List Binding; effects : List Effect
  entries : List ModelEntry; kept : List Nat                          -- what is left, and its places in the source
  graph : Graph
def normalize (g : Graph) (m : String) : Except String Normal

structure BoundH (g m) (scope : Coverage) (n : Normal) (c : Context) : Prop where
  normal  : normalize g m = .ok n
  read    : readC n.graph m = .ok c
  scope   : n.scope c.base.scope = some scope                         -- in the places of the source
  limits  : (n.limits c).isSome = true                                -- each constraint has a place in the source
  commits : n.commits m c = true
def SafeH g m scope := ∃ n c, BoundH g m scope n c ∧ c.Safe
def ViolationH g m scope tr f := ∃ n c, BoundH g m scope n c ∧ c.Violation tr f
def SilentH g m := no verdict of either kind, under any scope
```

`normalize` checks the source as written and substitutes afterwards, because the substitution forgets what the
check needs. `let (h, r) = x.op(..);` becomes `let ?t = x.op(..); let (h, r) = ?t;`, which the elaborator already
reads as `Act.bind` and an `Act.match_ false` with one arm. No source can write the name `?t`.

For the type restrictions in F0014 rev 2.12, `dormantOf` starts with the entries of **every** model and
spec in the file. It follows calls, type references and constructors by name. Shared names reach all
matching declarations. If the walk runs out of depth, all declarations must pass the usual checks.
State and handler methods, trait signatures, struct fields, derived fields and constant initializers
remain roots. The normal form keeps unused declarations. A constant such as `const C: Set<any Net> = {};`
still has to evaluate, so its type uses the selected handler and its initializer stays unchanged.

An invariant may inspect a handler field such as `self.net.full` and may call helpers that do so. The reader
starts with every action and every listed step predicate of the state. It follows method names and paths
transitively, including calls on the second state. Only functions outside that set may read such a field.
An incomplete walk grants no access. This is conservative when a method of another type has the same name.
The same observers may ask `enabled(self.take())` or `enabled(self.net.recv())` for a declared operation
on an unkeyed field. The probe evaluates the arguments as observations and discards the successors.
A fault while looking for successors leaves the question open.

In a parameterless temporal formula, a reference to an observer or a closure over a state can name a
predicate. The closure gets the same restrictions as a step's second state. The formula passes unchanged
to the temporal reader and gives no extra premise to the safety check.

A plain trait with actions must have a local binding and a single instance per field. The reader checks
the signatures of its methods before substituting the implementation. A declared `fn` with `&self`
can read the field before a move. A declared `spec fn` is available only to observers. Neither kind of
read moves the field, and neither gives access to its internals. The binding table records the plain
trait with an empty list of F0014 operations. The implementation must keep specification
methods out of the call graph of every ordinary method and action.

An effect implementation can call its own private functions and actions.
Only the declared operations are available through the client slot. Plain
traits still require an exact match between declaration and implementation.
An update may write `logs: self.logs`, including for a keyed field, if no
instance of that field has been taken. A different field or an old copy
after a move is refused.

For both effects and plain traits, the reader also accepts a declared `action` with
`&self` in a `let`. A borrow may use the current local after a move. It cannot use the
old receiver. A borrowed action contributes no operation mark. After an effect operation,
`committed` still checks that a read cannot disable the step.

To find unused actions the reader follows calls from every setting of this model
and every state function. A choice from a named type after an operation in one
of those unused actions cannot affect this model. The source still has to
return the right instance on each path and the compiled commit check still runs.

A plain implementation can hold a concrete field of another implementation when each
implements just the same plain trait. The elaborator leaves the wrapper's source intact.
It binds the result of an inner action once per choice, then matches the irrefutable
pattern against that result.

In a `let` pattern, an unqualified name binds even if it starts with an underscore or names
a constructor. This applies to both parts of an operation result. Match arms keep their own
constructor rules.

What `normalizes_iff` gives for a normal form:

- `settings`, `accounted`, `binding_source`: an entry of the model is an entry of the normal model at a known
  place, or a binding that was used. It is never both, and nothing else appears.
- `bound_once`: each effect has one binding, and no two share a handler.
- `identity`, `declared`, `handler_kept`, `body_kept`, `elsewhere`: the same file, entry and list of models. Only
  declarations of effects and bound traits go. Handlers and pure functions keep their bodies.
- `operations_named`, `compiled_act`: the actions that `commits` takes for operations are those that the source
  declares, and the table has their bodies.
- `recover_full`: under `Full`, every entry of the source has been read.

And for a program with `commits`:

- `BoundH.committed`: whatever follows an operation, up to the state that the step gives, ends with a state, a
  fault or a gap. It never ends with nothing.
- `bind_each`: that holds for each result of the operation. One that goes on does not cover for another.
- `bind_fault`, `bind_gap`: a fault or a gap after an operation is one of the step.

## For 13C

1. Read with `normalize` and `readC n.graph m`, and check `n.scope`, `n.limits` and `n.commits`. `BoundH` has the
   five equations, and `kernel_rfl%` proves each. Do not claim anything about `n.graph` alone: `readC` accepts
   a normal form that does not commit.
2. `safeH bound starts body` without constraints, and `safeHC` with them. `body` splits over subtrees with
   `Clean.node` and `CleanC.node`, as for other models. `violationH bound h` for a trace.
3. `safeH_normal` and `violationH_normal` turn a verdict into `SafeC` or `ViolationC` of `n.graph`, and back. So an
   existing claim about `n.graph` composes with `BoundH`, and the claim has to state `g`, `m` and `n.bindings`.
4. Report a setting at its place in the source: `n.locate` maps it, and `n.scope` maps a scope. In
   `post::fair`, `fairness` is entry 2 of the source and entry 0 of the normal form.
5. `readS` and `readR` are not connected. A model with `refines` has no normal form. A step property takes a
   second state as a parameter, which holds instances, so it is refused here, and by Rust as well.
6. A refusal is one of three: `normalize` gives a reason, `readC` refuses the normal form, or `commits` is false.
   `silentH_of_refused`, `silentH_of_unread` and `silentH_of_uncommitted` say that none has a verdict.
7. `V11HandleSearch.mainH` takes a graph, a model, a limit and a certificate path. It prints `safe`, `violation`,
   `refused`, `unread`, `uncommitted`, `gap`, `hidden` or `large`, and writes the certificate for the first two.
8. A statement that uses `SafeH` rests on `V11Handle`, `V11HandleCommit` and `V11HandleRead` as well. They need to
   go on its list of files. This lane writes no `p1` list, since it has no statement of its own.

An action may return a full state literal. It must give every declared field
once. A slot can carry its current instance or take the latest result of its
operation. For plain traits the move check follows declaration order in a
literal and written order in an update, matching the lowered expressions.

## Where this is stricter than Rust

Rust accepts these, and they have no verdict here. `STRICTER` in `controls/handle/run.py` lists every such case
of the Rust corpus.

- Effects in more than one file, imports, a model with a base, `refines`, and a handler that serves two effects.
- An observer that compares whole handlers, reads a handler through a keyed slot or takes the state
  as a parameter.
- A choice with a binder after an operation in a reachable action, even from a type that has values.
  `any { a, b }` is accepted.

Rust refuses nothing in its corpus that is accepted here. An action that ends with nothing after an operation
is an error of the search in Rust. Here the source is refused.

The search of the engine and its traces are observed evidence. No theorem depends on them.
