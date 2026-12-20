# SI-05 · Independent source submission

## What to send

Create a small, original Vrai model in plain UTF-8 `.spock` files. Choose the problem, names, values, state and property yourself. The question is whether the checker discovers every use of a generic method from ordinary source, including uses in code the model never runs.

Return one directory with the following layout. Tell the coordinator the selected model name once in your handoff. Use that name in all three versions.

```text
original/entry.spock
reordered/entry.spock
nested/entry.spock
```

Each directory is self-contained. Put any imported files beside its entry. Include exactly the files loaded by that entry. Submit ordinary source files only, with no links, extra directories or metadata. No generated trees, catalog, request list, expected keys, type tables, proof files, test code or patches.

| Version | What to write |
| --- | --- |
| `original` | Call a method of one generic struct with at least two different type argument tuples. Repeat one specialization at two distinct call sites. Put one call in an ordinary top-level `fn` outside any `impl`. Nobody should invoke that function or name it in model settings. Also call a generic method inside an action or predicate named by the selected model. |
| `reordered` | Swap the order of at least two whole declarations in the same file, leaving the imports in place. Keep each declaration intact. Keep file names, import order, call arguments, model settings and selected model unchanged. Moving the uncalled function across the state implementation can change which specialization the checker encounters first. |
| `nested` | Start from the original. In one generic call, replace one positional argument with a generic call that takes the old argument directly as one of its own arguments. Keep the same result type. Make no other changes. Both the parser and production checker must still accept it. |

A specialization means a particular declaring struct, including its module, and its **resolved type arguments**. Different value arguments alone do not create a second specialization. Two methods of the same struct at the same types share the allocation. Use the same generic method and type arguments at least twice in the source. Executing one site twice does not qualify.

For `nested`, an argument `E` can become `OWNER::<TYPE>::METHOD(E, ...)`. Use a method already declared in `original`. The host must recover `original` by replacing that inner call with `E`.

Work from this brief alone. Do not inspect the test suite, implementation, prior models or other submissions. Do not run the discovery gate or tune the model against its output. Submit all three versions together. Keep the first submitted files intact. If a correction is necessary, send it as a separate revision.

## How to write the source

The fragments below describe syntax. Place the declarations at file scope. You do not need a module header or a main function. Replace the uppercase placeholders with your own names, expressions or comma-separated lists. Omit the ellipsis and any optional pieces you do not use. Each function or action ends with an expression without a semicolon. Statements and model settings take semicolons. Use simple distinct identifiers, such as a letter followed by letters, digits or underscores. Avoid keywords, built-in type names and method names beginning with `__law_`.

### Generic declarations

```text
struct OWNER<T> { FIELD: T }
impl<T> OWNER<T> {
    fn METHOD(PARAM: TYPE, ...) -> T { SELECTOR }
}
```

* Use exactly one stored field of the first type parameter and one inherent implementation in the same file. Supply one or more functions, each with distinct named parameters. No receiver, method type parameters, actions, constraints, traits, derived methods or specifications on this declaration.
* A parameter type is the first type parameter or one fixed ground type. Ground types are `Bool`, `Nat`, `Int`, `Seq<Nat>`, `Seq<Int>`, `Set<Nat>` and `Set<Int>`. A method always returns the first type parameter.
* A second **type** parameter is optional. Spell the header `struct OWNER<T, U>` and the implementation `impl<T, U> OWNER<T, U>`. Preserve binder order. The second type contributes to specialization identity. Keep it out of field types, method signatures and bodies. At a call it may be a ground type or a literal range `L..H` or `L..=H`. Use plain decimal tokens for the endpoints, without arithmetic or names. The exclusive high endpoint and its predecessor must fit signed 64-bit integers.
* The declaration and implementation may choose their own binder names. The built-ins `Bool`, `Int`, `Nat`, `Option`, `Seq`, `Set` and `Map` are reserved. Use unique method names within an implementation.

### Selector bodies

A selector chooses a result from parameters or Boolean literals. Its whole body is one expression. The following is recursive grammar. A vertical bar separates alternatives.

```text
SELECTOR = PARAM | true | false | { SELECTOR } | IF_CHAIN
IF_CHAIN = if GUARD { SELECTOR } else { SELECTOR }
         | if GUARD { SELECTOR } else IF_CHAIN
GUARD    = a Boolean-valued SELECTOR
```

No statements, numeric literals, field accesses, operators or calls inside a selector. An `else if` chain must end in `else`. Every method must typecheck for every reached tuple of its owner, even when the call names another method. Both selected and unselected arms count.

The simplest way to satisfy the type rules is to choose between parameters of the first type under Boolean guards. Fixed types may also participate. At a parameter read the supported changes are `Nat` to `Int`, checked `Int` to `Nat`, and checked `Set<Int>` to `Set<Nat>`. A negative integer cannot pass a checked conversion to a natural. Keep sequences at matching element types. Conversions belong at the parameter read. A surrounding expression block cannot introduce another narrowing. The checker joins all arms of a flattened chain, including the final arm. A mix of natural and signed integer results joins to `Int` after any required conversions. Each chain's resulting type must equal the expected result or guard type.

### Calls and ordinary bodies

```text
OWNER::<TYPE>::METHOD(ARG, ...)
MODULE::OWNER::<TYPE, EXTRA>::METHOD(ARG, ...)
fn CALLER(PARAM: TYPE, ...) -> RESULT { BODY }
```

The module qualifier and second type argument are independent options. The first type argument must be a ground type. Use nonnegative decimal literals for `Nat`, signed integers for `Int` and `true` or `false` for `Bool`. Use positional arguments in declaration order. No named arguments, omitted type arguments, receiver calls or calls to ordinary functions. A generic call cannot occur inside another call's arguments, except for the single intentional violation in `nested`.

Ordinary functions and actions have no generic parameters. Their types and fields may use ground types or simple declared type names. An ordinary body is zero or more statements followed by a result expression.

* Bind a local with `let NAME = EXPR;` or `let NAME: GROUND = EXPR;`. Actions can also use `require CONDITION;`. A false requirement refuses the action. Use one name per binding.
* Use local names, `self` in a receiver method, field reads, integer and Boolean literals, nested blocks, complete conditionals and concrete struct construction `STATE { FIELD: EXPR, ... }`. Write a conditional as `if CONDITION { LEFT } else { RIGHT }`. A guard must be Boolean. The first arm must have a type without needing an expected type from another arm. Avoid empty collection literals there.
* Generic calls may appear directly in lets, results, guards, conditional arms or explicit struct fields. Keep them out of field bases, unary or binary operands and sequence or set elements. Bind the result first if you need it in arithmetic or a comparison. Ordinary arithmetic such as `+` and `-`, comparisons such as `==` and `>=`, Boolean operators, sequences `[A, B]` and sets `{A, B}` are available with call-free operands.
* Use only plain structs, inherent implementations, ordinary functions and actions, model declarations and ordinary module imports. For a sibling file `MODULE.spock`, use `use MODULE as ALIAS;` and qualify imported calls with `ALIAS::`. No import arguments, item lists or wildcard imports. Exclude traits, interfaces, variants, generic aliases, constants, derived declarations and other generated code. The rules apply to every loaded file and every ordinary body.

### Model and selection

A minimal state-machine shape is shown schematically. The method names on the right of the model settings must match your declarations. Keep the setting names on the left as written.

```text
struct STATE { FIELD: TYPE, ... }
impl STATE {
    action START() -> STATE { INITIAL_BODY }
    action STEP(self) -> STATE { NEXT_BODY }
    fn PROPERTY(self) -> Bool { PREDICATE }
}
model MODEL {
    init = STATE::START;
    next = STATE::STEP;
    invariants = [STATE::PROPERTY];
    deadlock = false;
}
```

Build the initial state with a concrete struct expression. The step may return `self`. Your property must return a Boolean. A parameterless ordinary function uses `fn NAME() -> TYPE { BODY }`. Use `self.FIELD` to read the state. A model has one unambiguous selected name. The settings after resolving any model inheritance may contain only paths, Boolean values or lists of paths. Keep generic calls out of settings. A single model per entry is enough. If you inherit a model, write `..BASE;` inside the child before its settings.

For direct numeric comparisons by the host, a convenient shape is a single `Int` state field, one deterministic initial state and a step that stutters or refuses. Calls with one scalar type argument, scalar formals and literal integer or Boolean actuals allow a separate body evaluation. These conveniences do not define discovery eligibility.

## How the host will judge the submission

All three versions must parse and typecheck. The host will check that the first two have the same declarations in different orders, that every call is found automatically, and that repeated calls share one specialization. The third version must be refused by discovery specifically for nesting. The model's property need not hold for this test.

Keep the model small enough to run within ordinary checker limits. Each distinct specialization queues every method of its declaring struct once, followed by a single empty poll for the whole queue. The checker allows 100000 polls per drain and has separate limits on expression depth. A resource limit is reported separately. A valid in-scope model that the checker accepts but discovery cannot reconcile counts against the tool. The host preserves the first result.
