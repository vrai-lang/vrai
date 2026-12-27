# B1 action rules

Reusable translation and fault preservation theorems for F0028 (#248, #249) and #602 (B1).
Consumer: the structural translator `F0029.Machine.produce` in the pinned scalar library
(`../b1provider`). Nothing here issues a certificate or changes the translator.

Each theorem relates two independent meanings of one source expression: `SourceSem.run`,
and the step that `Machine.walk` emits. `Agrees` means the same candidates, in the same
order, with the same repetitions, and the same fault bit. A gap in the source semantics
never agrees with anything.

| File | Rules |
|---|---|
| `RangeRule` | Literal integer ranges support blocks and ordered arms with inclusive and half-open bounds. Inclusive expression ranges also allow computed integer endpoints, including those selected by quantified conditions. At the minimum exclusive endpoint, a domain is empty and a range type is refused. Candidates follow ascending binder order, including an empty run when the upper endpoint is smaller. |
| `ActionRules` | `require`, `let`, block, action `if` with `else`, `any { .. }`, choice with a block or ordered arms over a computed scalar singleton, two Boolean expressions or two integer expressions known to have plain integer type, terminal `self` and `self.method()`. Choice elements may use quantified guards. `unique`: one source meaning has one emitted observation. `rejected`: a step with another observation in one related state, such as a changed guard, is not a translation. |
| `RecordRule` | Complete record literals and partial updates of `self`, with explicit or shorthand fields. A fault of any written field is the fault of the update. |
| `ActionReader` | One total reader for all these forms and its soundness (`walks`), a method body as the producer reads it (`method`), and a table of methods in declaration order (`table`). |

The rules take the scalar reader as a parameter (`Scalars`). A new operator needs its own
`Emitted` proof and no change to an action rule. No rule names a model, a field or a
source position.

The call rule is about calls in tail position without arguments. The body of the callee is
related for every ambient environment, so a local of the caller cannot reach it. A method
may call only methods declared before it, which is also what the producer accepts.

## Programs

| File | Contents |
|---|---|
| `QuantifiedRule` | Universal and existential guards over literal integer ranges (expression or type), inclusive ranges with computed endpoints, computed Boolean or plain integer pairs and computed scalar singletons. Guards compose under nested negation, conjunction, disjunction, implication, Boolean equality and inequality. They can also test membership in a computed scalar singleton or pair. Each set element can itself be a quantified guard. Scalar conditionals admit quantified tests and quantified expressions in either arm. Integer results can feed `==`, `!=`, `<`, `>`, `>=`, `<=`, `+`, `-`, `*`, `/` and `%`. Singletons, pairs, inclusive range endpoints and statement-free bodies can nest quantifiers and read outer binders. Evaluation stops at the first decisive result or fault. |
| `ScalarReaders` | Four proved scalar readers and a union: the whole B1 scalar language with free helper calls (`core`), the same without calls and blocks but independent of B1 admission (`simple`), and local references and Boolean literals with the `+`, `-`, `*`, `/`, `%`, `<`, `>`, `>=`, `<=`, `==`, `!=`, `!`, `&&`, `\|\|`, `==>` and singleton and pair membership rules of `../p2` (`extended`), plus `quantified`. |
| `ProgramRule` | `Translates g m`: the producer issues a core model for the source model, and its transition is the source transition in every state of the declared types, reachable or not. `classified` gives it to every program that the B1 classifier admits. `translated`: every program that `admit` admits, in every layout of functions and methods that the producer can reach. `refused`: a core model that differs in one state is not a translation. |
| `ProducerRule` | `accepted g m` reads the requested source only: `admit` on its frame, and a file with one state, one `impl` and no type or constant. `emitted`: for every accepted source, every core model that the producer issues has the source transition. The proof follows the producer through its passes over functions, methods and helpers (`linked`), so no emitted term is computed or compared. |
| `Models` | `die_hard`, `two_phase_handshake` and `hour_clock` from the exporter's output for the unchanged corpus files, and one changed guard for each of the first two, which is refused. |
| `Controls` | `calls.spock`: nested calls, a repeated call, a fault beside four candidates, and a caller's local with the callee's name. Another order, a missing repetition and a removed fault are refused. A forward call and a recursive call are not admitted, also not by the producer. |

The extended reader also accepts a scalar `if` with statement-free arms of
the same type and a computed condition or arm. It uses the existing rule
for evaluating only the selected arm. The simple reader still handles
conditionals whose three children are all literals or local names.

An action `if` uses the producer's two complementary guards. Its test can fault,
and the selected arm can disable the action or emit repeated choices. The
source charge covers the test and both arms and consumes one action step.

The guard variants of `calls.spock` test division by zero, truncation toward zero,
a strict comparison between quotient and remainder, and an operand fault on the right.
For disjunction, a true left comparison enables the branch without dividing. A false
one exposes the division fault or takes the result of the right comparison.
`toggle.spock` tests both states of a Boolean record with a partial integer guard
between two identical choices.

`emitted` does not say that the producer issues a core model. For each program in `Models` the
kernel still runs the producer once to see that it does.

## Limits

* `emitted` is about the transition. The initial states and the predicates of a program
  outside the B1 classifier are not covered. For `die_hard`, `Production.Produced` covers them.
* No model constants, `one_of` draws, method calls with arguments or calls whose result is bound.
  An action `if` needs an `else`. A draw binds one name over a supported set or integer range.
* The exporter and the graph decoder are trusted, as in `../p2`.
* No safety verdict. `Translates` relates the translated model, not a search result.

## Check

`just library <out> <lean>`, then `just check <out> <lean> <exporter>`. The first compiles the 419
pinned modules from their Git objects, without the lane guard of `../b1provider/build.py`, and
requires every object to equal its pin. The commits in `../b1provider/sources.json` must be in
the clone. The exporter is the `surface_ast_dump` example. Both compare all
of `bin` and `lib` of the Lean toolchain with the stock release, because `bin/lean` is only a
launcher.

The check compares the 419 objects with their pins, exports each graph from the file as it is or
with one exact change, and compiles the modules. It then requires:

* Each `.lean` file here is in `theorems.json`, and its theorems are exactly the ones listed. A
  new or renamed theorem needs a new line there. The three `../p2` modules have a list too.
* No constant of any module, private or not, reaches an axiom beyond `propext`,
  `Classical.choice` and `Quot.sound`. A separate process reads this from the compiled objects.
* The kernel accepts each module a second time (`leanchecker`).
* A module prints nothing, also no warning, and has no `example`: Lean does not keep one, so
  nothing could audit it.

`theorems.json` lists names, not statements. That a statement became weaker is for the reviewer.
`just test <lean>` shows the check refusing a small module for each of these reasons. The workflow
`b1-rules.yml` runs all three from source for a pull request or a push to main that changes their
inputs. It is not a gate.
