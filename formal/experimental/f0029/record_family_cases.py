"""Installed driver controls for #574. Only the tests know the protocol."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from driver import digest
from driver_cases import check, contains, expect
from finite_cases import SPECS


# Keep the implementation, including all seven actions and the policy, verbatim.
# These are ordinary safety requests. None of them is an assumption.
PREDICATES = """
    fn all_prepared(self) -> Bool {
        all rm: RM {
            !(Commit in self.msgs) || (rm in self.tm_prepared && PreparedMsg { rm } in self.msgs)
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
PUBLISH = Path(__file__).resolve().parent / "fixtures/publish.spock"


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
    # The certified CLI requires canonical sources, even when TMPDIR is a symlink.
    return paths[0].resolve(strict=True), paths[1].resolve(strict=True)


def stalled_case(folder: Path) -> Path:
    stalled = folder / "stalled.spock"
    source = PUBLISH.read_text()
    guard = "require self.phase[w] == Waiting || w in self.published;"
    expect(source.count(guard), 1)
    stalled.write_text(source.replace(guard, "require self.phase[w] == Waiting;"))
    return stalled


def label_collisions(folder: Path) -> list[Path]:
    # The anchor only declares w1 and w2. The first conflict is at size three.
    source = PUBLISH.read_text()
    boundary = "impl State {"
    expect(source.count(boundary), 1)
    cases = []
    for kind, declaration in (
        ("function", "fn w3(v: Bool) -> Bool { v }"),
        ("parameter", "fn copy(w3: Bool) -> Bool { w3 }"),
    ):
        path = folder / f"publish-{kind}.spock"
        path.write_text(source.replace(boundary, f"{declaration}\n\n{boundary}"))
        cases.append(path)
    return cases


def exported(dump: Path, paths: tuple[Path, Path]) -> None:
    folder = paths[0].parent
    workers = [PUBLISH, stalled_case(folder), *label_collisions(folder)]
    for source in [*paths, *workers]:
        model = MODEL if source in paths else "workers"
        graph = json.loads(subprocess.check_output([dump, source.name], cwd=source.parent))
        expect(graph.get("error"), None)
        expect(graph["lowered"], {model: None})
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
    evidence = answer["evidence"]
    expect(evidence["domain"], {"positive_atoms": {"carrier": "RM"}})
    expect([claim["status"] for claim in evidence["claims"]], ["established"] * len(GOALS))
    expect({item["subject"]: item["status"] for item in evidence["mandatory"]},
           dict(initialization="established", type_checks="established", deadlock="established"))
    print(evidence["receipt"], answer["verification"])
    wrong = check(cli, safe, MODEL, 15, "--family", "Worker")
    expect(wrong["evidence"]["conclusion"]["status"], "unsupported")
    contains(wrong["attempts"][0]["diagnostic"], "expected the sole atom carrier")
    failed = check(cli, premature, MODEL, 15, "--family", "RM")
    expect(failed["evidence"]["domain"], evidence["domain"])
    expect(failed["evidence"]["conclusion"]["status"], "inconclusive")
    obligation = failed["evidence"]["conclusion"]["obligation"]
    contains(obligation, "RecordStep")
    print(obligation)
    # Different record width, one tail set, no global choice, a different stem.
    publish = check(cli, PUBLISH, "workers", 0, "--family", "Worker")
    workers = publish["artifact"]["subject"]
    expect(publish["evidence"]["method"], "parametric_induction")
    expect((workers["carrier"], workers["anchor"], workers["deadlock"]), ("Worker", 2, True))
    expect(workers["invariants"], [["State", "recorded"]])
    expect(workers["inductive"], [])
    expect(workers["assumptions"], [])
    print(publish["evidence"]["receipt"], publish["verification"])
    blocked = check(cli, stalled_case(safe.parent), "workers", 15, "--family", "Worker")
    contains(blocked["evidence"]["conclusion"]["obligation"], "RecordStep")
    for source in label_collisions(safe.parent):
        collision = check(cli, source, "workers", 15, "--family", "Worker")
        expect(collision["evidence"]["conclusion"]["status"], "unsupported")
        contains(collision["attempts"][0]["diagnostic"], "family label conflicts")
    prior = check(cli, SPECS / "tcommit.spock", MODEL, 0, "--family", "RM")
    expect(prior["evidence"]["method"], "parametric_induction")
    managers = prior["artifact"]["subject"]
    expect((managers["carrier"], managers["stem"], managers["anchor"]), ("RM", "r", 3))
    expect(managers["deadlock"], False)
    expect(managers["invariants"], [["State", "consistent"]])
    expect(managers["inductive"], [])
    expect(managers["assumptions"], [])
    expect(prior["evidence"]["domain"], {"positive_atoms": {"carrier": "RM"}})
    print(prior["evidence"]["receipt"], prior["verification"])


if __name__ == "__main__":
    with TemporaryDirectory() as root:
        pair = fixtures(Path(root))
        cli = Path(sys.argv[2]).resolve()
        print(cli.name, digest(cli.read_bytes()))
        if sys.argv[1] == "export":
            exported(cli, pair)
        elif sys.argv[1] == "observe":
            for path, model, error in [
                (pair[0], MODEL, None),
                (pair[1], MODEL, "invariant State::all_prepared is violated"),
                (PUBLISH, "workers", None),
                (stalled_case(Path(root)), "workers", "deadlock"),
            ]:
                run = subprocess.run([cli, "check", path.name, "--model", model],
                                     cwd=path.parent, capture_output=True, text=True)
                output = run.stdout + run.stderr
                print(output)
                if error:
                    contains(output, error)
                expect(run.returncode, 1 if error else 0)
        elif sys.argv[1] == "test":
            installed(cli, pair)
        else:
            raise SystemExit("expected export, observe or test")
