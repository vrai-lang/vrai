"""Host evidence for the generated predicate on bounded_publish.workers."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from driver_cases import check, expect
from record_family_cases import PUBLISH


SOURCE = PUBLISH.with_name("bounded_publish.spock")


def mutant_source(root: Path) -> Path:
    mutant = root.resolve(strict=True) / SOURCE.name
    original = SOURCE.read_text()
    expect(original.count("stamp: 0 }"), 1)
    mutant.write_text(original.replace("stamp: 0 }", "stamp: 2 }"))
    return mutant


def export_mutant(dump: Path, case: Path) -> None:
    case.mkdir(mode=0o700)
    source = mutant_source(case)
    graph = subprocess.check_output([dump, source.name], cwd=source.parent,
                                    env=dict(os.environ, VRAI_CAPTURE="1"))
    (case / "surface.json").write_bytes(graph)
    (case / "selection").write_text("workers")


def installed(cli: Path, case: Path, negative: Path | None = None) -> None:
    dump = cli.parent / "proof-only/surface_ast_dump"
    export = subprocess.check_output([dump, SOURCE.name], cwd=SOURCE.parent,
                                     env=dict(os.environ, VRAI_CAPTURE="1"))
    expect((case / "selection").read_text(), "workers")
    expect(json.loads(export), json.loads((case / "surface.json").read_bytes()))
    answer = check(cli, SOURCE, "workers", 0, "--family", "Worker")
    subject = answer["artifact"]["subject"]
    expect((subject["carrier"], subject["stem"], subject["anchor"]), ("Worker", "w", 2))
    expect((subject["deadlock"], subject["generated"]), (True, 1))
    expect(subject["invariants"], [["State", "recorded"]])
    expect((subject["assumptions"], subject["inductive"]), ([], []))
    evidence = answer["evidence"]
    expect(evidence["method"], "parametric_induction")
    expect(evidence["domain"], {"positive_atoms": {"carrier": "Worker"}})
    expect([claim["status"] for claim in evidence["claims"]], ["established"])
    expect({item["subject"]: item["status"] for item in evidence["mandatory"]},
           dict(initialization="established", type_checks="established", deadlock="established"))
    print(evidence["receipt"], answer["verification"])

    with TemporaryDirectory() as root:
        mutant = mutant_source(Path(root))
        family = check(cli, mutant, "workers", 15, "--family", "Worker")
        expect(family["evidence"]["conclusion"]["status"], "inconclusive")
        witness = check(cli, mutant, "workers", 1, strategy="finite")
        if negative is not None:
            expect((negative / "selection").read_text(), "workers")
            expect(witness["artifact"]["surface"], json.loads((negative / "surface.json").read_bytes()))
        expect(witness["evidence"]["conclusion"]["failure"], "generated")
        expect(len(witness["artifact"]["evidence"]["failure"]["trace"]), 1)
        expect(any(row["status"] == "refuted" for row in witness["evidence"]["claims"]), False)
        print("Only the generated bound fails at initialization")


if __name__ == "__main__":
    if sys.argv[1] == "export-mutant":
        export_mutant(Path(sys.argv[2]).resolve(strict=True), Path(sys.argv[3]))
    else:
        installed(Path(sys.argv[1]).resolve(strict=True), Path(sys.argv[2]),
                  Path(sys.argv[3]) if len(sys.argv) > 3 else None)
