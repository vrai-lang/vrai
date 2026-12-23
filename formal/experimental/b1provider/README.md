# F0029 private scalar provider, Block 12 CP3

This component supplies the experimental strict checker with two unchanged
single-input leaves from `02cabdba38586cd56664026cc72b27af21a72d19` and a
rebuild of their isolated Lean library. The Rust parent is
`c4917fbb3ca54df1b2404633d73e2e06dd6ddfb5`. The candidate owner binds the
component, selector and evaluator into the installed checker identity.
The provider has no dispatch or publication authority.

## Reproduction boundary

The component's `just check` takes the absolute lane guard and compiler paths.
It reads Git blobs and checks the pins, import order, closure and rejection
cases without running Lean. The candidate build calls `build.py` with
`--repo`, `--lean`, `--lane` and either `--verify-only` for preflight or
`--out` for a fresh absolute Ops scratch directory. Preflight cannot create
a library. A shallow checkout missing any listed commit fails closed.

`sources.json` records the 419 project imports in dependency order. Each
entry fixes the original commit and path, source SHA256 and expected object
SHA256. Its digest is
`742113a544325f80f9c1a05a05a3b4069120164225de5b916097126c09c73caf`.

| Source | Modules | Role |
| --- | ---: | --- |
| `cd26ecc94` | 248 | Frozen shared proof and evaluator sources |
| `02cabdba3` | 114 | Scalar compiler, semantics, worklist and packet proofs |
| `ddd98b99b` | 9 | Setup |
| `6917014ae` | 9 | Record assembly |
| `670467489` | 18 | Preload and load |
| `a43ae8ffd` | 3 | Start and readiness |
| `14db4ff9b` | 16 | Reachability, safety, replay and row links |
| `74f986d52` | 1 | Safe cover |
| `c8fb88c6a` | 1 | Ordinary worklist tactic |

Ops builds from empty directories under the pinned lane guard and stock
Lean 4.37.0. The sole project search path contains the current attempt's
previously checked modules. In particular the provider's `SpockIR.Eval`
comes from `cd26ecc94`. The foundation checker has a distinct evaluator.
Neither library supplies objects to the other.

Check each result before compiling the next module. Recheck both complete
trees, tools, lock and leaves before renaming the library to `out/lib`.
Require 419 regular objects and SHA256
`50f7d26860232f6ae48180fff3e791d59ea6192710a3418dd92e7b762cbce234`
over lines of lowercase SHA256, two spaces, relative POSIX object path and
LF, sorted by path. Compare with the independently retained OPS-106
inventory. Preserve the first mismatch and stop on any drift. Never
substitute a diagnostic object, update a failed pin or resume a partial
build. Record candidate SHA, build log, per-module time, guard peaks and
the independently recomputed library digest for cross-component review.

## Attempt and proof audit

1. The parent creates a private directory containing the retained full
   `packet.json` in `vrai.rust-search/3`, independent `expected.json` identity
   and `input` (lowercase SHA256 of packet bytes without a trailing newline
   in the digest file). It stages the pinned leaves there.
2. Compile `B1Provider.lean` to a fresh `B1Provider.olean` using the isolated
   library. Each quotation independently reads all three inputs. Kernel
   confirmation, equality including the raw text and ordinary acceptance on
   the second read give `Kernel.establish` and `Verified.verdict`. Closure
   proves containment and count. A named violation proves source replay
   and engine naming. No sample proof selects an answer.
3. Only after zero exit, run `B1Emit.lean` with that library and the attempt
   directory. It walks the verdict's type and body dependencies, requires
   both quotations, the worklist proof, continuation exclusion, all four
   named checks, the row bridge and the safe cover. It rejects legacy
   translation or verification imports and constants, as well as axioms
   outside `propext`, `Quot.sound` and `Classical.choice`. Preserve this
   process's audit output for each attempt.
4. The emitter writes the second read to `checked.packet` and a private
   `vrai.rust-search-claim/3` proposal to `proposal.json`, with contract
   `vrai.b1-source/1`, input digest, run, model and typed result. The parent
   must check both process exits, unchanged proof object, exact packet echo,
   independently computed input and response digests, identity, complete
   result and post-run seal before any publication. A digest string checked
   in Lean alone cannot establish custody. Discard the entire attempt on
   failure, including a proposal left by a process that later failed.

The retained diagnostic is a reference for reproducibility and dependency
checks. A clean candidate build, independent review and installed acceptance
are separate gates.
