# Finite safety scope classifier

The source-only classifier for [#580](https://github.com/vrai-lang/vrai/issues/580) lives in `formal/experimental/scope`. It reads the parsed graph, the model name and the command line options. It never reads resolver, translator or evidence output. Run `just experimental-scope RUNNER OUT` from that directory.

## Witnessed exclusions and reopening criteria

This section is for the [#536](https://github.com/vrai-lang/vrai/issues/536) ledger. Each family below lies outside the confirmed first graduation, by the cited row of the grammar. On a plain-checked input, the classifier gives each one a witnessed first refusal. A translator that accepts the input does not change that refusal.

| Family | Grammar row | Refusal | Example |
|---|---|---|---|
| Range aliases, `type Slot = 0..2;` | F4 lists atom carriers, variants, the generic helper, the state struct and its impl. Aliases are not listed. | `declaration` at the alias | the `guarded` fixture of F0029 |
| Set union and intersection, `s \| {w}`, `s & t` | X8 | `expression "set or bit operator"` at the operator | the `publish` every-N family |
| Set difference, `s - t` on sets | X8 | `expression "set difference"` at the operator | see the controls |
| Parameterized top-level functions, `fn copy3(v: Bool) -> Bool` | F4 admits only closed `fn () -> Bool` assumptions | `declaration` at the function | the `ports` coverage family |

**Reopening criteria.**

1. **Range aliases and finite set union, together, as one future widening.**
   - Measure first. Count the affected selections in the pinned inventory, the G2 cohort and the sealed blind inputs. Record the translator outcome of each as it stands.
   - Then admit both in the grammar and in the classifier, with source semantics for both (#531), and with controls in each direction:
     - an alias used as a field type, a binder domain and a table key;
     - a union of a field with a literal, and a union whose result is stored into a bounded set.
   - The widening needs its own owner confirmation. It also needs its own differential against the plain checker on every affected input, with zero completeness counterexamples.
2. **General functions come later.** They need call semantics with argument evaluation order, recursion refusal across function and helper calls, and the depth adequacy result below.

Set difference reopens with set union. Until then, every subtraction whose operands are not both known to be integers is refused, as described below.

## Subtraction operands

`-` is both integer subtraction and set difference. The classifier tells them apart by a source-derived kind for each operand:

- integer literals, arithmetic, `.len()`;
- reads of state fields, parameters, local bindings and constants of `Int`, `Nat` or range type;
- table lookups whose value type is one of those;
- conditionals whose branches agree.

The kind comes from declared types in the source only. A subtraction is admitted only when both operands are integers. Every other subtraction is refused, whether its operands are sets or of unknown kind.

## Provisional depth bound

The syntactic depth bound is provisional at 256. The classifier counts nesting of syntax nodes: an expression, block, statement, binder, type or argument is one level. The resolver's `visit 256` and the checker's `checkDepth` count different operations. The bound is frozen only after two things:

- measuring the deepest in-scope input of every input set in the #536 ledger;
- proving that every input within the bound fits both of those budgets.

Until then, `Depth` refusals are evidence of a provisional limit, and a control on both sides of the bound uses the measured nesting of `lost_update`.
