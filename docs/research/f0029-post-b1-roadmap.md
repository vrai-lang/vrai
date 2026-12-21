# F0029 post-B1 roadmap

Josh Vera [approved this roadmap on 21 December 2026](https://github.com/vrai-lang/vrai/issues/522#issuecomment-7909906151)
for [evidence-producing elaboration](../F0029-evidence-producing-elaboration.md)
([#543](https://github.com/vrai-lang/vrai/issues/543)). The
[B1 feasibility gate](https://github.com/vrai-lang/vrai/issues/602) and
the checkpoint 4 (CP4) decision remain in force. This plan authorizes
no merges, new trust assumptions, policy relaxations or implementation
from CP5 onward.

## 1. Establish one reviewed mainline baseline

Contain the
[continuation-order risk](https://github.com/vrai-lang/vrai/issues/608)
on both providers before or in the same change as the streaming-bind
repair. Integrate the [signed B0 route](https://github.com/vrai-lang/vrai/issues/605)
and the deadlock route in one driver. Keep distinct versioned contracts
and reject each route's packets on the other. Rerun installation,
statement, dependency and continuation controls on that baseline.

Preserve the tested [kernel optimizations](https://github.com/vrai-lang/vrai/issues/553)
and cap explicit-state scaling at CP12. Keep
[si05](https://github.com/vrai-lang/vrai/issues/604) and Lasso expansion
parked. Wait for this reviewed baseline before starting any further
post-B1 feature branches. Prebuilt
distribution requires independent reproducibility and trust review
and separate approval.

## 2. Target structural safety for unchanged `two_phase_handshake`

Make this the first structural corpus safety target. Prove the supported
continuation case for the IR and execution mode that actually ran.
Continue to refuse unsupported cases. Count restored `lost_update`
results separately from new certifications. Keep
[eligibility and estimated opportunities](https://github.com/vrai-lang/vrai/issues/606)
separate from [measured certification coverage and cost](https://github.com/vrai-lang/vrai/issues/586).

After `two_phase_handshake`, compare two extensions from the same baseline.
Estimate the proof cost of constants, atoms, maps, quantification and
assumptions for [`die_harder.three_and_five`](../../spock/specs/die_harder.spock).
Estimate the proof cost for [`tcommit.three_rms`](../../spock/specs/tcommit.spock)
separately, including its multi-yield actions. Rank the extensions twice,
once by newly certified corpus identities per unit of proof cost and once
by newly certified model families per unit of proof cost.

Share resolved identities and environments, typed operations and ordered
request maps while keeping the source semantics independent. Freeze the
implementation, then test unseen variants with zero per-model proofs,
rules or installations. Defer specialized numerics and broad multi-file
tooling.

## 3. Pilot a separately tagged proof-only source safety claim

Toward [checked inductive invariants](https://github.com/vrai-lang/vrai/issues/557),
check initialization, preservation and safety through the reviewed
issuance gate. Prove an explicit bridge to independent `SourceSem`.
The claim covers structural source safety and makes no search claim.

First check agreement with explicit exploration on small cases. Then
test a guarded million-state `Int` counter and a distinct two-field
conservation model without materializing ranges. Test overflow and
reachable bugs. Unproved obligations stay unresolved. A violation
requires checked replay.

The experimental target is under 10 seconds for kernel checking.
Report CLI time and cold installation cost separately. Graduation
requires evidence on unchanged corpus models.
