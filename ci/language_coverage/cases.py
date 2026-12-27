from pathlib import Path

HERE = Path("ci/language_coverage")
CLI = Path("formal/experimental/f0/frontend/cli")
BIN = "spock/target/gate/spock"
DUMPS = ["spock/target/" + profile + "/examples/surface_ast_dump" for profile in ("release", "gate")]
FLAGS = ["--experimental-source-certificate", "--experimental-allow-projection"]
P = str(HERE / "pilot.spock")
R = "spock/examples/retry_delivery.spock"
CASES = {
    "option.present": ((P, "option"), (P, "absent")),
    "step.change": ((P, "step"), (P, "skip")),
    "constraint.edge": ((P, "boundary"), (P, "beyond")),
    "fair.property": ((P, "fair"), (P, "unfair")),
    "branch.recover": (("spock/examples/recovery_routes.spock", "every_site_recoverable"),
                       (str(HERE / "stranded.spock"), "every_site_recoverable")),
    "chance.retry": ((R, "fair_coin"), (R, "scheduler_can_refuse")),
    "fair.moves": ((P, "moving"), (P, "missing")),
}
