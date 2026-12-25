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
| `ActionRules` | `require`, `let`, block, `any { .. }`, terminal `self.method()`. `unique`: one source meaning has one emitted observation. `rejected`: a step with another observation in one related state, such as a changed guard, is not a translation. |
| `RecordRule` | Complete record literals and partial updates of `self`, with explicit or shorthand fields. A fault of any written field is the fault of the update. |
| `ActionReader` | One total reader for all these forms and its soundness (`walks`), a method body as the producer reads it (`method`), and a table of methods in declaration order (`table`). |

The rules take the scalar reader as a parameter (`Scalars`). A new operator needs its own
`Emitted` proof and no change to an action rule. No rule names a model, a field or a
source position.

The call rule is about calls in tail position without arguments. The body of the callee is
related for every ambient environment, so a local of the caller cannot reach it. A method
may call only methods declared before it, which is also what the producer accepts.

## Check

`just check <library> <lean>`. The library is the output of `../b1provider/build.py`. The
check compares all 419 objects and the Lean binary with their pins, compiles the modules
with warnings as errors, and refuses any axiom beyond `propext`, `Classical.choice` and
`Quot.sound`. No CI workflow runs this directory.
