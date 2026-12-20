"""Installed fixed induction diagnostics, strengthening and independent replay."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from driver import require
from driver_cases import check, contains, expect
from finite_cases import SPECS
from induction_control import control
from signed_cases import fixtures, replace_once


def diagnostic(result: dict, phase: str) -> dict:
    conclusion = result["evidence"]["conclusion"]
    expect(conclusion["status"], "inconclusive")
    original, marker, payload = conclusion["obligation"].rpartition(
        " | counterexample to induction (reachability unknown) ")
    require(marker and original.startswith(phase + ":"), str(conclusion))
    return json.loads(payload)


def inputs(out: Path) -> tuple[Path, Path]:
    fixtures(SPECS / "lost_update.spock", out)
    strong = out / "strong.spock"
    strong.write_text(replace_once(strong.read_text(),
        "[State::no_lost_update, State::phases]",
        "[State::no_lost_update];\n    inductive = [State::phases]"))
    auxiliary = out / "aux.spock"
    control(SPECS / "key_value_store.spock", auxiliary)
    auxiliary.write_text(replace_once(auxiliary.read_text(),
        "[State::tx_lifecycle, State::no_open]",
        "[State::tx_lifecycle];\n    inductive = [State::no_open]"))
    return strong, auxiliary


def branch_inputs(exporter: Path, out: Path, scratch: Path) -> None:
    text = (SPECS / "lost_update.spock").read_text()
    text = replace_once(text, "    fn terminated",
                        "    fn reflexive(self) -> Bool { self.x == self.x }\n\n    fn terminated")
    text = text.replace("[State::no_lost_update]", "[State::no_lost_update, State::reflexive]")
    for width in (16, 17):
        source = out / f"width{width}.spock"
        source.write_text(replace_once(text, "self.write(p)", ", ".join(["self.write(p)"] * width)))
        (scratch / f"width{width}.json").write_bytes(
            subprocess.check_output([exporter, source.name], cwd=out))


def cases(cli: Path, out: Path, surface: Path) -> None:
    lost = SPECS / "lost_update.spock"
    weak = check(cli, lost, "one_proc", 15, strategy="inductive")
    edge = diagnostic(weak, "InductionSafety")
    expect((edge["role"], edge["occurrence"], edge["fails"]),
           ("invariants", 0, "State::no_lost_update"))
    expect(edge["pre"], {"x": 0, "pc": [["a", "Write"]], "reg": [["a", 1]]})
    expect(edge["post"], {"x": 2, "pc": [["a", "Done"]], "reg": [["a", 1]]})
    expect(edge["action"][0], "State::next")
    require({"method": "write", "parameter": "p", "value": "a"} in edge["action"], str(edge))
    print(json.dumps(edge), flush=True)

    strong, auxiliary = inputs(out)
    proof = check(cli, strong, "one_proc", 0)
    expect(proof["evidence"]["method"], "induction")
    expect(len(proof["evidence"]["claims"]), 1)
    surface.write_bytes(subprocess.check_output(
        [cli.parent / "proof-only" / "surface_ast_dump", strong.name], cwd=out))
    branch_inputs(cli.parent / "proof-only" / "surface_ast_dump", out, surface.parent)

    # A false auxiliary predicate must never become a refuted user claim.
    pending = check(cli, auxiliary, "small", 15)
    edge = diagnostic(pending, "InductionAdvance")
    expect((edge["role"], edge["occurrence"], edge["fails"]), ("inductive", 0, "State::no_open"))
    contains(str(edge["action"]), "open_tx")
    expect(len(pending["evidence"]["claims"]), 1)

    broken = check(cli, lost, "two_procs", 1)
    witness = out / "witness.json"
    witness.write_text(json.dumps(broken["artifact"]))
    replay = check(cli, lost, "two_procs", 1, "--witness", str(witness))
    expect(replay["strategy"], "replay")
    expect(replay["evidence"]["conclusion"], broken["evidence"]["conclusion"])


if __name__ == "__main__":
    with TemporaryDirectory(dir="/private/tmp") as folder:
        cases(Path(sys.argv[1]).resolve(), Path(folder), Path(sys.argv[2]))
