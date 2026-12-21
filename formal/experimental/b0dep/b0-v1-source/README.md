# G9 dependency inventories for vrai.b0-source/1

**UNSIGNED. All seven proposed pins await independent review of this
refresh and Josh Vera's batched sign-off on #605.** A successful comparison
checks drift only. It grants no approval of the shared definitions,
generator exemptions or source statement. The separate nine-statement
policy in `ci/experimental/f0029/b0-review.json` remains unsigned.

These are the exact OPS-103 G8R5 outputs for the retained packets.
D1 at `e14e88923b94dff1ab4bf464eb9a17b2a9f986c4` compares both raw and
alias-expanded fingerprints. The subject remains B0 at
`cd26ecc945029b9f5f5d86f511768581bd6c6051` with Lean 4.37.0.

| Retained packet | D1 inventory | SHA256 |
| --- | --- | --- |
| Closure | [b0_safe.inventory](b0_safe.inventory) | `8bb20815a1eedec6392b229b91a5158acc4b4f4e0d1767d17b514fe0ecdeefe1` |
| Violation | [b0_bad.inventory](b0_bad.inventory) | `1ddad39fd8bbe2537cf1b65e0019d3c88a251e195d86c63d4aa0d8f1b4b6308b` |

## Compare the retained builds

Use the [audit recipe](justfile) with five absolute paths in order.

1. The D1 checkout at the revision above, with its root justfile.
2. The approved `lane_lean.py` runner.
3. The retained packet directory containing `b0_safe` and `b0_bad`.
4. The G8 merged module directory, including all 707 legacy modules.
5. A new scratch directory outside both checkouts.

The recipe checks [both packets and their compiled modules](packets.sha256).
It stages the [unsigned config](b0-v1-source.unsigned.conf) with D1's
legacy list in scratch and adds the corresponding inventory path. It
runs `experimental-b0-dep-audit` in comparison mode and checks the exact
bytes. The upstream policy stays unchanged. Substitution of the JSON,
compiled kernel or verification module across packets must fail at the
checksum check. Swapping the inventory alone changes two root rows and
seven constant rows despite identical SHA256s for all nine printed
statements. A fresh invocation can change the quoted packet.

## What changed since G8R4

Each packet retains the same roots, import closure, constants, trust and
axioms as its baseline at `f3348b1d2`. All 2,233 candidates are checked.
The draft keeps D1's roots, exclusions, legacy prefixes and five original
pins. The only additions are the following independently triaged pairs.
The identity pins cover the subject body and only the named legacy match.

| Subject and identity | Legacy counterpart | Shared shape |
| --- | --- | --- |
| [F0029.Frame.Assumption.expr](../../f0029/ModelInputs.lean#L25-L30) `7e94a71e8c9a3a62` | [Pipeline.Surface.Tr.Fragment.LocalRef.name](../../../Pipeline/Pipeline/Surface/Tr/FragmentLetInput.lean#L48-L59) | One identifier in a Surface path, with separate path and expression spans. The existing record pin does not cover this function. |
| [F0029.Raw.branch](../../f0029/Raw.lean#L67-L68) `8ccc36e905318a15` | [Pipeline.Surface.Tr.RangeState.branch](../../../Pipeline/Pipeline/Surface/Tr/RangeState/Terms.lean#L114-L115) | A Surface conditional with an empty statement list and an explicit else. |

### Generator exemptions for human review

All 3,994 exemption keys and anchors remain unchanged. Unfolding adds
270 subject-to-legacy matches across 132 rows per packet. Of those rows,
129 are matchers and three are splitters. Thirty matchers and two
splitters gain their first legacy match. In total 1,005 exemption rows
now name at least one legacy definition.

**The matched matcher and construction count increases from 435 to 465**
per packet, with the same subjects on both. Review all 426 matchers and
39 constructions in the proposed batch. The matcher anchor is a label.
The rebuild comparison supplies the evidence for the pattern table.
Three Lowering matchers still fail to reproduce from their types and
remain candidates without a legacy match. They are
`Pipeline.Lowering.simS_bind.match_1_9`,
`Pipeline.Lowering.simS_bind.match_1_13` and
`Pipeline.Lowering.enS_bind.match_1_10`.

Each OPS-103 report contains the eight known `List.tail!` panic diagnostics
from `Lean.Meta.mkSizeOfFn`, starting at line 20455 of `run/report.txt`.
D1 attempts the size-of rebuild at `DepAudit.lean:536` and recognizes these
eight `.casesOn` definitions as inductive constructions. None has a
legacy match. The parser ignores the diagnostics. Keep them visible in
the review alongside the comparison result.
