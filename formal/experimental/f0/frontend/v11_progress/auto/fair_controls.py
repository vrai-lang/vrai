"""Run mixed requests through the same selector. Only these tests know the expected answers."""
import sys

import fair

HERE = "formal/experimental/f0/frontend/v11_progress/auto/controls"
CASES = (
    ("signal.spock::blocked", "open", "may leave the constraint"),
    ("service.spock::holds", "Full", ""),
    ("signal.spock::strong", "Filter.Claim", "constraints@"),
    ("service.spock::missed", "open", "descent"),
    ("missing-input", "open", "reader"),
    ("signal.spock::stutter", "open", "no reply or changing action"),
    ("short.spock::holds", "Full", ""),
    ("service.spock::unpaid", "open", "safety"),
    ("signal.spock::weak", "Filter.Claim", "constraints@"),
    ("service.spock::stalled", "open", "descent"),
    ("signal.spock::deferred", "open", "fail to reply"),
)


def main() -> None:
    paths, proposer = fair.setup(sys.argv[1:])
    # The symbolic state is longer than the diagnostic. Its tail cannot
    # explain why a fair extension was refused.
    refusal = fair.check(paths, proposer, len(CASES), "spock/specs/replicated_log.spock::insufficiently_fair_a")
    if refusal.claim != "open" or "fair action may leave the constraint" not in refusal.detail:
        raise SystemExit(f"missing admission failure: {refusal}")
    print("long refusal", refusal.detail[:100], flush=True)
    for slot, (source, claim, why) in enumerate(CASES):
        result = fair.check(paths, proposer, slot, f"{HERE}/{source}")
        if result.claim != claim or why not in result.detail:
            raise SystemExit(f"{source}: expected {claim} {why}, got {result}")
        print(source, result.claim, result.detail[:120], flush=True)


if __name__ == "__main__":
    main()
