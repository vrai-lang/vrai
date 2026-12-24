# Symmetry reduction: the API of lane 16Q

Experimental and unsigned. It covers one finite atom type, as `symmetry = [T]` names it, after RFD0007 and
`spock_engine/src/symmetry.rs`. No existing file changed. `V11Orbit*` is in namespace `F0.V11`, and the claim
is in `OrbitStatementV11`.

## What a result says

```lean
def readO (g : Graph) (m : String) : Except Refusal OrbitContext     -- readC, and the one symmetry
def SafeO (g) (m) (scope : Coverage) (count : Nat) : Prop
def ViolationO (g) (m) (scope : Coverage) (tr : List V) (f : Failure) : Prop

inductive OrbitStatementV11.Outcome | safe (states : Nat) | violation (trace) (failure)
def OrbitStatementV11.Claim (g) (m) (scope : Scope) (symmetry : Grouping) (pending) (out : Outcome) : Prop
```

Both outcomes are about the **unreduced** graph. Representatives occur only in proofs.

- `SafeO`: no reachable state fails. Every renaming of the atoms maps starts, raw steps and failures onto
  themselves (a deadlock is such a failure). At most `count` concrete states are reachable, and
  `count <= 2000`.
- `ViolationO`: `tr` (last state first) is a counterexample of the unreduced graph, and so is every renaming
  of it.
- `Claim` takes `symmetry` out of the omissions and names its position and type instead. `accounted` says that
  nothing else vanishes. `claim_states` gives the `SourceStatementV11.Claim` of the same model.

## Modules

| Module | Holds |
|---|---|
| `V11Orbit` | `Shape` (where a type holds atoms), renaming with re-sorted sets and maps, `readO`, the meaning |
| `V11OrbitLaws` | composition, inverses, and all permutations |
| `V11OrbitEval` | an evaluator that answers only what no renaming changes; otherwise a gap |
| `V11OrbitOps`, `V11OrbitTransport` | `interp_ren`: the ordinary evaluator agrees, at every renaming |
| `V11OrbitCert` | `closedO` with `safeO`, and `brokenO`, `lift` with `violationO` |
| `V11OrbitRefuse` | `silentO_of_refused`, `unsafeO_of_uneven`: no result exists |
| `V11OrbitQuote`, `V11OrbitAudit` | certificate files (`canonical-v11/orbit/1`), `auditOrbit` |
| `V11OrbitSearch` | the untrusted search. No proof may import it |

## What the kernel checks

```lean
theorem safeO (bound : BoundO g m scope ⟨⟨p, []⟩, k, n, s⟩)
    (h : closedO n p s reps starts count = true) : SafeO g m scope count
theorem violationO (bound : BoundO g m scope ⟨⟨p, []⟩, k, n, s⟩) (reduced : brokenO n p s hops f = true)
    (lifted : lift n s hops = tr) (replay : broken p tr f = true) : ViolationO g m scope tr f
```

- **Closure.** Every renaming of a start is a start. Each start, and each raw successor of a representative, comes
  with a permutation. The kernel checks that it is a bijection and leads to a listed representative. Each
  representative is the least of its orbit under `V.cmp`, and no representative fails.
- **Cap.** `count` is the sum of the orbit sizes, and `count <= 2000`. There is no cap on representatives alone.
- **Lifting.** `lift` composes the permutations along the trace. The ordinary `broken` then replays the result on
  the unreduced graph.

## What has no result

`readO` refuses:

- any `properties`. The engine allows safety of the past, and liveness if the symmetry renames nothing;
- constraints, and more than one symmetric type;
- more than 6 atoms, which is 720 renamings. The engine allows 9! of them;
- a constant that some renaming changes, and a recursive type that holds the atoms.

The evaluator has no answer, so there is no certificate, for:

- `choose` with several matches, and a quantifier that is decided by one atom and faults at another;
- an atom named in the source. The engine refuses such a file;
- a comprehension over atoms that makes a sequence, repeats a table key or faults;
- `min`, `max`, `subsets`, `maps`, `flatten`, `closure`, `sum`, `slice` and `setAt` on values that hold atoms;
- a binder over a compound type that holds atoms, such as `Option<T>`. A binder over `T` itself is fine.

These are limits of the checker. Only the controls that use `SilentO` or `unsafeO_of_uneven` prove that no result
exists.

## Checks

Run from `controls/orbit/`:

```console
$ just build BUILD LEAN
$ just controls BUILD OUT LEAN DUMP
$ just p1 BUILD
$ just engine OUT SPOCK
```

`controls` proves 10 models with 5 checks each: the searches agree with the expected counts; the reduced proof; the
unreduced proof; the comparison of the two; the claim. For a safe model the comparison proves that the orbits, state by
state, are the certificate of the unreduced graph.

| Model | Verdict | Representatives | Concrete states |
|---|---|---|---|
| `museum_capacity::ticketed_entry` | safe | 3 | 7 |
| `museum_capacity::open_door` | invariant slot 0 fails, `expect` retained in the scope | trace of 4 | trace of 4 |
| `relay::relay` | safe | 4 | 13 |
| `relay::third_runner` | invariant slot 1 fails, each step renamed | trace of 4 | trace of 4 |
| `relay::last_runner` | deadlock | trace of 4 | trace of 4 |
| `clinic::clinic` | safe, with tables, sequences and quantifiers | 20 | 78 |
| `orders::unique` | safe, `choose` with one match | 4 | 7 |
| `orders::nobody` | step fault, `choose` without a match | trace of 3 | trace of 3 |
| `caps::within` | safe | 126 | 1296 |
| `caps::exactly` | safe, at the cap | 1001 | 2000 |

The controls break one thing at a time. `caps::beyond` (210 representatives, 2401 states) and `caps::one_more` (1001
and 2001) pass every part of `closedO` but the cap. `engine` compares the certificates with the Rust engine. That is
observed evidence, never a verdict.

## For the owners of shared files

- `V11Audit.searchModules` and `searchNames` should list `V11OrbitSearch` and `F0.V11.OrbitSearch`. Until then a
  proof about symmetry needs `auditOrbit`.
- `v11/justfile` `build` needs the goals `V11OrbitSearch V11OrbitRefuse V11OrbitAudit OrbitStatementV11`, and
  `p1.py` `LISTS` needs `"OrbitStatementV11": "p1_orbit.json"`. `controls/orbit/p1_orbit.py` can go then.
- `prove.py` does not try the orbit search. A ledger row for a symmetric model still lists `symmetry` as an omission.
- Several symmetric types, and symmetry together with another reduction, are deferred. `Grouping` holds one type.
