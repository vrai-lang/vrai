# Patterns, in Rust and here

Rust reads a pattern in two ways, and so does this lane. `lower.rs` has `pattern` for an arm of a `match` and for
`require let`, and `bind_pattern` for a `let`, a binder, a parameter of a closure and a callback of `Option` or `Result`.
`V11Elab.pattern` and `V11Elab.binding` are the same two. Assumptions, generic functions and closures use these as well.

The rule: where both give a meaning it is the same one, and what Rust refuses has no meaning here. The right column may
refuse more. `controls/generic/shapes.py` compares the two on every shape below, but for those marked "read only".

## Arms and `require let`

| Pattern | Rust, `pattern` | Lean, `V11Elab.pattern` |
| --- | --- | --- |
| `_` | matches | the same |
| `1` | `Int`, `Nat`, a range, `Rational`, a fixed width (the last two read only) | the first three, else refused |
| `true` | `Bool` | the same |
| `1u8`, `1.5`, `'a'`, `"a"` (read only) | a literal of its type | refused |
| `x`, a constructor of the type | the constructor. Refused if it has fields | the same |
| `x`, a constructor of one other type, for a variant or `Option` | refused | the same |
| `x`, the same, for a struct, a tuple, `Int` or `Bool` | lowercase binds, uppercase refused | the same |
| `x`, a constructor of several other types | lowercase binds, uppercase refused | the same |
| `x`, no constructor, a constant or not | binds | binds, including names starting with `_`. Uppercase refused for variants, `Option` and `Result` |
| `None` | the constructor for `Option`, else binds | the constructor for `Option`, refused for other variants and `Result`, otherwise binds |
| `T::x` | the constructor, also by an alias of `T`. Never binds | the constructor or refused |
| `Option::None`, `Option::Some(p)`, `Result::Ok(p)` | refused | refused |
| `C(p, q)`, `Some(p)`, `Ok(p)`, `Err(p)` | that constructor, with as many fields. Each part is a pattern | the same |
| `A {}`, `A()` for a constructor without fields, `C(p)` for one with named fields | the constructor | refused |
| `S { a: p }`, `C { a: p }` | each field once, all of them or `..`. Each part is a pattern | the same |
| `S { a }`, `C { a }` | `S { a: a }`: that `a` is a pattern, and can be a constructor | the same (was: always binds) |
| `Self { a }` (read only) | the struct of the `impl` | refused |
| `(p, q)` | each part is a pattern | the same |
| `p \| q` | the same names with the same types, in any order | the same |
| one name twice | the last one | refused |
| `require let p`, where `p` always matches | refused | refused |

## `let`, binders, parameters and callbacks

| Pattern | Rust, `bind_pattern` | Lean, `V11Elab.binding` |
| --- | --- | --- |
| `_` | matches. No binder by itself | the same |
| `x` | always binds, also if a constructor or a constant has the name | the same. `None` in a tuple or a struct is refused |
| `(p, q)` | each part is such a pattern | the same |
| `S { a: p }` | a struct. Each part is such a pattern. No binder by itself | the same |
| `S { a }` | binds `a`, also if a constructor has the name | the same |
| `Self { a }` (read only) | the struct of the `impl` | refused |
| `T::x`, `C(p)`, `C { a }` of a variant, `p \| q`, a literal | refused | refused |
| one name twice, also in two parameters of a closure | the last one, and a pattern over a plain parameter | refused |

## What a closure captures

Rust captures each local that the body reads, but for the names that the parameters bind. `V11Specialize.closure` does the
same. Its names are those of `patternNames`, which are the names of `binding`: `x`, and `a` for `S { a }`. The type or the
constructor in front of a pattern is none of them, and neither is `a` in `S { a: p }`.

An arm inside the body is no parameter. Its pattern goes through `V11Elab.pattern`, with the types of the copy.

## Depth

Each reader stops at a depth of 12,000, as the parser of Rust does. Where one stops, the source is refused. The two that
only collect names, `patternNames` and `allNames`, give no error of their own there. `specialize` refuses a file with a
deeper tree before (`every`), so neither can lose a name.

## Imports and effects

`V11LinkImports.pattern` and `V11Link.pattern` rename the constructors of a pattern before `V11Elab` reads it. Both refuse a
field `S { a }` where a constructor is named `a`, and a name of a `let` that is a constructor. `V11Handle` decides only which
instances a name hides. It counts every name of a pattern, so it refuses more, and `V11Elab` reads the result.
