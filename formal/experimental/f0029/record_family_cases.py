"""Installed driver controls for #574. Only the tests know the protocol."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from driver_cases import check, contains, expect
from finite_cases import SPECS


# Keep the implementation, including all seven actions and the policy, verbatim.
# These are ordinary safety requests. None of them is an assumption.
PREDICATES = """
    fn all_prepared(self) -> Bool {
        !(Commit in self.msgs) || all rm: RM {
            rm in self.tm_prepared && PreparedMsg { rm } in self.msgs
        }
    }

    fn decision(self) -> Bool {
        (self.tm_state == Init && !(Commit in self.msgs) && !(Abort in self.msgs)) ||
        (self.tm_state == Done { committed: true } && Commit in self.msgs && !(Abort in self.msgs)) ||
        (self.tm_state == Done { committed: false } && Abort in self.msgs && !(Commit in self.msgs))
    }

    fn votes(self) -> Bool {
        all rm: RM {
            (!(rm in self.tm_prepared) || PreparedMsg { rm } in self.msgs) &&
            (!(PreparedMsg { rm } in self.msgs) || Abort in self.msgs ||
                self.rm_state[rm] == Prepared || self.rm_state[rm] == Committed) &&
            (!(self.rm_state[rm] == Committed) || Commit in self.msgs)
        }
    }
"""
GOALS = ["consistent", "all_prepared", "decision", "votes"]
MODEL = "three_rms"


def fixtures(folder: Path) -> tuple[Path, Path]:
    original = (SPECS / "two_phase.spock").read_text()
    boundary = "\n}\n\n// TLC:"
    goals = "invariants = [State::consistent];"
    guard = " && all rm: RM { rm in self.tm_prepared }"
    for fragment in (boundary, goals, guard):
        expect(original.count(fragment), 1)
    refs = ", ".join("State::" + name for name in GOALS)
    safe = original.replace(boundary, PREDICATES + boundary).replace(goals, f"invariants = [{refs}];")
    paths = folder / "prepared.spock", folder / "premature.spock"
    paths[0].write_text(safe)
    paths[1].write_text(safe.replace(guard, ""))
    return paths


def exported(dump: Path, paths: tuple[Path, Path]) -> None:
    for source in paths:
        graph = json.loads(subprocess.check_output([dump, source.name], cwd=source.parent))
        expect(graph.get("error"), None)
        expect(graph["lowered"], {MODEL: None})
        print(source.name, "parsed and lowered")


def installed(cli: Path, paths: tuple[Path, Path]) -> None:
    safe, premature = paths
    answer = check(cli, safe, MODEL, 0, "--family", "RM")
    expect(answer["strategy"], "parametric")
    expect(answer["evidence"]["method"], "parametric_induction")
    subject = answer["artifact"]["subject"]
    expect((subject["carrier"], subject["stem"], subject["anchor"]), ("RM", "r", 3))
    expect(subject["deadlock"], True)
    expect(subject["invariants"], [["State", name] for name in GOALS])
    expect(len(answer["evidence"]["claims"]), len(GOALS))
    print(answer["verification"])
    failed = check(cli, premature, MODEL, 15, "--family", "RM")
    obligation = failed["evidence"]["conclusion"]["obligation"]
    contains(obligation, "RecordStep")
    print(obligation)
    prior = check(cli, SPECS / "tcommit.spock", MODEL, 0, "--family", "RM")
    expect(prior["evidence"]["method"], "parametric_induction")


if __name__ == "__main__":
    with TemporaryDirectory() as root:
        pair = fixtures(Path(root))
        if sys.argv[1] == "export":
            exported(Path(sys.argv[2]).resolve(), pair)
        elif sys.argv[1] == "observe":
            cli = Path(sys.argv[2]).resolve()
            for path, code in zip(pair, (0, 1), strict=True):
                run = subprocess.run([cli, "check", path.name, "--model", MODEL],
                                     cwd=path.parent, capture_output=True, text=True)
                output = run.stdout + run.stderr
                print(output)
                if code:
                    contains(output, "invariant State::all_prepared is violated")
                expect(run.returncode, code)
        elif sys.argv[1] == "test":
            installed(Path(sys.argv[2]).resolve(), pair)
        else:
            raise SystemExit("expected export, observe or test")
