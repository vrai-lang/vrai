"""Exercise automatic selection, without naming a reader in the request."""
import sys

from request import request
from run import CLOCK, GRAPHS, Lane


def main() -> None:
    lane = Lane(sys.argv[1:5])
    lane.library()
    entry = GRAPHS["families"][0]
    for model, expected in (
        ("recurrent", ("holds", "holds", "holds")),
        ("intermittent", ("refuted", "holds", "refuted")),
        ("missing", ("refuted", "refuted", "refuted")),
    ):
        actual = request(lane, lane.out / model, entry, model)
        if actual != [*(f"family {word} 3.{i}" for i, word in enumerate(expected)), "open []"]:
            raise AssertionError((model, actual))
        print(model, *actual, flush=True)
    for model in ("watched", "vacant"):
        try:
            request(lane, lane.out / model, entry, model)
        except SystemExit as error:
            if not str(error).startswith("inconclusive: no two-state decision"):
                raise
        else:
            raise AssertionError(f"{model} must stay open")
        print(model, "open", flush=True)

    pilot = "ci/language_coverage/pilot.spock"
    for source, model, expected in ((pilot, "moving", "holds 3.0"), (pilot, "missing", "refuted 3.0"),
                                    (CLOCK, "live", "holds 3.0 3.1")):
        actual = request(lane, lane.out / f"ordinary_{model}", source, model)
        if actual != [expected, "omitted []", "open []"]:
            raise AssertionError((source, model, actual))
        print(source, model, *actual, flush=True)


if __name__ == "__main__":
    main()
