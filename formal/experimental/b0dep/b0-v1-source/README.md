# Pillar 1 signed B0 dependency inventories

On 2026-12-22 Josh Vera recorded “sign off on Pillar 1” for
`fbe4a8f265774b8ae3f8c077ea94fca9531b689d` after independent review
`p1-review-fbe4a8f26` returned READY. This fresh #577 decision applies
only to that #605 candidate. The earlier signature on `cd26ecc94` remains
specific to its own revision.

[Run.verified](../../f0029/RustSearchVerify.lean) is the mandatory issuance
gate. The downstream [Run.sourceReading](../../f0029/B0V1Reading.lean#L17-L26)
explicitly requires continuation eligibility and projects a source receipt
for a closure or named invariant violation. It excludes deadlock results.

Josh reviewed the [nine roots and seven shared-definition pins](b0-v1-source.conf)
and both inventories below. Each has 31,972 lines and 810 changes from G9
(`3fc90fd99`). Four root fingerprints changed. Only `Run.sourceReading`
changed its printed statement digest.

| Root under F0029 | Closure | Violation |
| --- | --- | --- |
| B0.V1.attach | ab40cdf8ef8f57a1 | ab40cdf8ef8f57a1 |
| B0.V1.checkedPacket | 733cf3a3f481ecec | 733cf3a3f481ecec |
| RustSearch.Run.sourceReading | dc5f86e8913157b0 | 9ec2700cbc9ee732 |
| RustSearch.Run.verified | 31b3c343a4df2237 | cfc3a5ec7afaf69a |

| Signed inventory | SHA-256 |
| --- | --- |
| [Closure](b0_safe.inventory) | `4ddec181b92d40403410a5993917c8cf1bb1fb15a56d95899e67c0164d778d1e` |
| [Violation](b0_bad.inventory) | `6170233ace0559ffc18c5b681395483e2b8aec9143170b1884c41bce0eccb5fe` |

## Recheck the retained proof packets

Use the [justfile](justfile) with D1 at
`e14e88923b94dff1ab4bf464eb9a17b2a9f986c4` and Lean 4.37.0.
The `unit` recipe takes the D1 checkout root. The `audit` recipe takes
five absolute paths in order, the D1 root, Lean runner, retained packet
directory, merged module store containing all 707 legacy modules, and
a new scratch directory. It checks [packet and object hashes](packets.sha256),
compares raw and alias-expanded fingerprints, and requires byte-identical
inventories. It never writes a new baseline.

The proof packets use earlier captures staged under the integrated schema.
The fresh installed CLI runs have separate identities. The original unsigned
comparisons failed for lack of reviewed inventories. Each packet also produced
eight `List.tail!` diagnostics following construction-exempt `.casesOn`
declarations with no legacy match. Retain those diagnostics with the reports.
