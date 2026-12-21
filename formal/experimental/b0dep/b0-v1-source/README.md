# G9 dependency inventories for vrai.b0-source/1

**Draft. Josh Vera's sign-off is pending independent review of G9 and
the D1 rerun with alias unfolding.** These are the two G8R4 observations
from #605 (OPS-102). A match checks for drift.
It grants no approval of the shared definitions, generator exemptions or
source statement. The separate nine-statement policy in
`ci/experimental/f0029/b0-review.json` remains unsigned.

| Retained packet | D1 inventory | SHA256 |
| --- | --- | --- |
| Closure | [b0_safe.inventory](b0_safe.inventory) | `fdf055d478edca56008ae0535fa0a4ce39d0e5e337e4126c63afc2c12183f7ca` |
| Violation | [b0_bad.inventory](b0_bad.inventory) | `1bcaeb58a0d2316b700564f4a60b87492fbbf258baf884774ed4f4052c4bfe5d` |

B0 revision `cd26ecc945029b9f5f5d86f511768581bd6c6051`, D1 revision
`43d4f8f8433091a7a9f47817fb0f1ca61bbe2aa5`, Lean 4.37.0. The v2 files
preserve D1's full output. Two root rows and seven constant rows differ
because the compiled theorem quotes the packet. All nine printed statement
hashes agree. A fresh invocation can change the quoted packet.

## Compare the retained builds

Use the [audit recipe](justfile) with five absolute paths in order.

1. The D1 checkout at the revision above, with its root justfile.
2. The approved `lane_lean.py` runner.
3. The retained packet directory containing `b0_safe` and `b0_bad`.
4. The G8 merged module directory, including all 707 legacy modules.
5. A new scratch directory outside both checkouts.

The recipe checks [the two packets and their compiled modules](packets.sha256).
For each packet it copies D1's `b0-v1-source.conf` to scratch, adds the
corresponding `inventory` directive and keeps the relative legacy list beside
the config. It runs `experimental-b0-dep-audit` in comparison mode and checks
the resulting bytes. It never regenerates the baseline.

## Review before signing

Both packets include the five shared matches and 3,994 generated exemptions.
Of the exemptions, 973 name at least one legacy match, including 396 matchers
and 39 inductive constructions. Retain these rows for review.

Both original G8R4 reports contain eight `List.tail!` panic diagnostics from
`Lean.Meta.mkSizeOfFn`, starting at line 20455 of each `run/report.txt`.
D1 tries the size-of generator at `DepAudit.lean:521` and later recognizes
these eight `.casesOn` definitions as inductive constructions. None of the
eight has a legacy match. The parser ignores the diagnostic lines. Review
them separately from the inventory comparison.

Compare both full inventories again after alias unfolding. Inspect additions,
removals and changes, including any new copy or stale shared pin, before
replacing either file. A pin on a structure does not cover its functions.
In particular, review `F0029.Frame.Assumption.expr` against
`Pipeline.Surface.Tr.Fragment.LocalRef.name` after unfolding `SExpr`.
