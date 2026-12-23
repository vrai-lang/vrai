"""Opt-in proof budgets for the seven resource-limited finite jobs."""
import canonical_finite
import run

if __name__ == "__main__":
    run.LIMITS.update(Witness=90, Replay=200, Audit=30)
    run.FUEL = 1500
    canonical_finite.main(expand=True)
