# Generic functions and closures: the interface of 13G

`map_seq(xs, fn(v) { v * g })` calls a function with type parameters and gives it a closure. `readC` has no
meaning for either. This lane gives them one, for the functions of one file. Nothing of the other v1.1 files
changes: the first-order form is an ordinary graph, and `readC` reads it as it reads any other.

| File | What it is |
| --- | --- |
| `V11Specialize.lean` | Copies of generic functions, and closures as data: `specialize`. Part of the statement. |
| `V11SpecializeRead.lean` | The relation of source and first-order form, and the verdicts. Part of the statement. |
| `V11SpecializeSem.lean` | What the generated `map`, `all` and `fold` compute, for every sequence and callback. |
| `V11SpecializeCert.lean` | Boolean checks for the kernel, with their soundness. |
| `V11SpecializeQuote.lean` | `firstOrder%`, `specialized%` and `specializedLimits%`, which write literals. |
| `V11SpecializeSearch.lean` | Untrusted search. No proof may import it. |
| `V11SpecializeTargets.lean`, `V11SpecializeControls.lean` | The two corpus models, and the controls. |

```
cd controls/generic
just build BUILD LEAN
just engine TARGET                               # optional: Rust with generic functions on
just controls BUILD OUT LEAN DUMP [TARGET/gate/spock]
```

## Targets

| Model | Verdict | Scope | Theorem |
| --- | --- | --- | --- |
| `generic_pipeline::calibrated_batch` | safe, 22 states | `Full` | `calibratedSafe` |
| `generic_pipeline::unclipped_gain` | `within_limits` is false after 4 states | `expect` at entry 4 is not read | `unclippedFails` |

The trace of the second, first state first: `[1, 2, 3]` with gain 1, the gain is 2, `[2, 4, 6]`, `[4, 8, 12]`.
`unclippedNotFull` says that no claim about it may hide `expect`. `calibrated_batch` has no `expect`, so its scope
is full.

## What the first-order form is

```
fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B)      fn map_seq<Int, Int>(xs: Seq<Int>, f: Fn?0) -> Seq<Int>
map_seq(rs, fn(v) { clamp(v * g, 10) })          map_seq<Int, Int>(rs, Closure?0?0(g))
map_seq(rs, fn(v) { v * g })                     map_seq<Int, Int>(rs, Closure?0?1(g))
                                                 type Fn?0 = Closure?0?0(Int) | Closure?0?1(Int);
                                                 fn apply?0(f?: Fn?0, p?0: Int) -> Int { match f? { .. } }
xs.map(f)                                        { let xs? = xs; let f? = f; [apply?0(f?, x?) for x? in xs?] }
xs.all(f)                                        { ..; all i? in 0..xs?.len() { apply?1(f?, xs?[i?]) } }
xs.fold(a, f)                                    { let xs? = xs; fold?0(xs?, 0, xs?.len(), a, f) }
```

A source cannot write a name with `?` or `<`, and the pass refuses a graph that has one.

```lean
structure Instance where function : String; args : List Ty; name : String
structure Normal where
  path : String; kept : List Nat                 -- places in the source of the declarations that stay
  made : Nat; instances : List Instance          -- how many declarations follow them, and the copies
  idle : List String                             -- generic functions that no call asks for
  graph : Graph
def specialize (g : Graph) (m : String) : Except String Normal

structure BoundG (g m) (scope : Coverage) (n : Normal) (c : Context) : Prop where
  normal : specialize g m = .ok n
  read   : readC n.graph m = .ok c
  scope  : c.base.scope = scope                  -- the places are those of the source, by `settings`
def SafeG g m scope := ∃ n c, BoundG g m scope n c ∧ c.Safe
def ViolationG g m scope tr f := ∃ n c, BoundG g m scope n c ∧ c.Violation tr f
def SilentG g m := no verdict of either kind, under any scope
```

`specializes_iff`: `specialize` computes the relation `Specializes`, or the graph has nothing to do and stays as
it is. What the relation gives:

- `settings`: the form has one model of the name, and it is equal to the model of the source. So every entry keeps
  its place, `expect`, `properties` and `constraints` among them, and a scope needs no translation.
- `identity`: the same entry, root, list of models, files and modules.
- `declared`: the declarations of the source come first, in their order. A function changes in its body only, and
  one without a generic call or a callback not at all. Everything else is equal.
- `accounted`: a declaration stays, or it is a generic function that has a copy or is in `idle`.
- `made_apart`, `copies`, `limited`: made names are apart from written ones, the last declarations are the copies in
  the order of `instances`, and no function has more than 128.
- `withinLimits_iff`: a new copy needs fewer than 128 before it, and a budget of 256 nodes that does not reach 0.

What the relation does not say: that a body means the same as before. The source has no other formal meaning, so
the pass is a part of the statement and has to be read. These help with that, and no verdict rests on them:

- `map_core`, `all_core`, `fold_core`, for every program, sequence and callback: the results in order, from the left
  and nothing after the first `false`, and the fold from the left. A fault of the callback is one of the whole.
- For the pipeline, `mapAt`, `foldAt` and `withinLimitsAt` check that the program has these terms. `raw_map`,
  `sum_fold` and `all_within` give their values for all readings and every gain.

## For 13C

1. Read with `specialize` and `readC n.graph m`. `BoundG` has the three equations, and `kernel_rfl%` proves each.
2. `safeG bound starts body` without constraints, and `safeGC` with them. `violationG bound h` for a trace.
3. Where `plainFile` holds of every file, `safeG_plain` and `violationG_plain` say that the verdicts are those of
   `SafeC` and `ViolationC`. That is every file of the pinned corpus but `generic_pipeline.spock`. A reader can
   call `specialize` always.
4. `safeG_normal` and `violationG_normal` turn a verdict into one of `n.graph`, and back. A claim has to state `g`
   and `m`, and should list `n.idle`: nothing is claimed about these functions, and nothing has checked their bodies.
5. A refusal is one of two: `specialize` gives a reason, or `readC` refuses the form. `silentG_of_refused` and
   `silentG_of_unread` say that neither has a verdict.
6. `V11SpecializeSearch.mainG` takes a graph, a model, a limit and a certificate path. It prints `safe`, `violation`,
   `refused`, `unread`, `gap`, `hidden` or `large`, and writes the certificate for the first two.
7. A statement that uses `SafeG` rests on `V11Specialize` and `V11SpecializeRead` as well. They need to go on its
   list of files. This lane writes no `p1` list, since it has no statement of its own.
8. The Rust gate is still closed: `lower.rs:864` refuses generic functions without `experimental-upstream`. That
   feature also opens `experimental-struct-lets`, action match guards (`lower.rs:1356`) and predicate patterns
   (`lower.rs:8386`). 13C needs a narrower one, and a test that these three stay closed under it. Nothing here
   admits them: a body goes through with the same guards, patterns and lets, and `readC` decides.
9. 13H has the same shape with `normalize`. The two passes do not know each other. A file with effects and generic
   functions has no verdict from either.

## Where this is stricter than Rust

Rust accepts these, and they have no verdict here. The controls hold one of each that is marked.

- Generic functions or callbacks in a program of several files, or beside an import (control).
- A closure stored in a sequence or returned by a generic function (controls). A local can hold
  a literal or the result of a direct call to a non-generic free function returning a closure literal.
- A function type as a type argument (control).
- Generic functions used outside a call or a callback, and generic methods (control), actions and types.
- The specializer handles function values for sequence `map` and `fold`, and for `all` and `any` on
  sequences and sets. The elaborator also applies literals and named functions directly for set
  `map`, sequence `find`, and `filter`, `flat_map` and `count` on both. On maps it applies
  `map_values` to each value and `filter`, `all` and `any` to keys paired with their values.
- A type parameter with the name of a type (control), or as the domain of a quantifier. A lifted closure
  can use `Self` for record literals and local type annotations. An unresolved `Self`, for example in a
  pattern in its body, still gives no verdict.
- A generic function and another function with one name (control).
- One name twice in the pattern of a `let` or a binder, or in the parameters of a closure (controls). Rust takes the
  last one, and a pattern over a plain parameter.

A pattern of a `let`, a binder or a parameter is not one of an arm: every name in it binds, also if a constructor has it
(`binding`, controls). [PATTERNS.md](PATTERNS.md) lists what each pattern means in Rust and here, and where this is
stricter. `controls/generic/shapes.py` compares the two on generated patterns.

What a closure captures is every local that its body reads, but for the names that its parameters bind (`patternNames`).
The type or the constructor in front of a pattern is none of these: in `fn(P { a: q }: P) { P < 2 }` the body reads the
local `P`, also if a constant has that name (controls).

In a `Temporal` function that names a generic, `formulaWalk` preserves the formula and its predicate signatures.
It specializes the bodies of typed single-state predicates with the enclosing binder values in scope. The ordinary
`readC` path still reads no property. A generic call only in a property does not itself select specialization.

Where the two differ the other way: `let ys: Seq<Nat> = xs` with `xs: Seq<Int>` is a type error in Rust. `readC`
accepts it and checks the elements, with or without generic functions. A source that Rust refuses can therefore
have a verdict here, as it could before. To close the difference, 13C can run the Rust front end first.

The search of the engine and its traces are observed evidence. No theorem depends on them.
