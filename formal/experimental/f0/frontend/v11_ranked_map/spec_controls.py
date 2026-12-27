"""Spec declarations only. Never call invariant discovery."""
from pathlib import Path
import sys
import tempfile

if not __debug__:
    sys.exit("spec ranking controls require assertions")

from ranked import HERE, ROOT, certify, check, declarations, export, replay


def run(build: Path, out: Path, dump: Path) -> None:
    source = "spock/specs/ewd998.spock"
    for entry, model in ((str((HERE / "controls/countdown.spock").relative_to(ROOT)), "countdown"),
                         (source, "small_live")):
        job = out / model
        graph = export(job, entry, model, dump)
        seconds, budget = certify(build, job, graph, model, declarations(graph, model), spec=True)
        replay(build / "lib", job, seconds, budget, spec=True)

    broken(build, out, dump)
    edges(build, out, dump)


def edges(build: Path, out: Path, dump: Path) -> None:
    from spec_run import run as settle
    entry = str((HERE / "controls/edges.spock").relative_to(ROOT))
    for model, reason in (("good", None), ("increase", "edge: a step raises the rank"),
                          ("blocked", "may stop a step of the helper"),
                          ("raw_exit", "outside the constraints"),
                          ("fault", "weak fairness does not follow")):
        job = out / model
        graph = export(job, entry, model, dump)
        if reason is None:
            (job / "original.json").write_bytes(graph)
            (job / "bin").symlink_to(build / "bin")
            settle(build / "lib", job)
            (job / "SpecMutations.lean").write_bytes((HERE / "SpecMutations.lean").read_bytes())
            check.compile_module(check.compiler(), build / "lib", job, "SpecMutations")
            continue
        try:
            certify(build, job, graph, model, declarations(graph, model), spec=True)
        except check.Refusal as error:
            if reason not in str(error):
                raise
            print(f"{model} rejected ({reason})")
        else:
            raise SystemExit(f"unexpected proof of {model}")


def broken(build: Path, out: Path, dump: Path) -> None:
    source = "spock/specs/ewd998.spock"
    # Only [0] changes. The round component alone does not decrease on every helper move.
    with tempfile.TemporaryDirectory() as tmp:
        original = ROOT / source
        mutant = Path(tmp) / original.name
        old = "ranking(async_termination_detection::main, [(State::rank,"
        assert old in original.read_text()
        mutant.write_text(original.read_text().replace(old, old.replace("::rank", "::round"), 1))
        imported = original.with_name("async_termination_detection.spock")
        (mutant.parent / imported.name).write_bytes(imported.read_bytes())
        job = out / "mutant"
        graph = export(job, str(mutant), "small_live", dump)
        (job / "original.json").write_bytes((out / "small_live/graph.json").read_bytes())
        (job / "BrokenSpec.lean").write_bytes((HERE / "BrokenSpec.lean").read_bytes())
        check.compile_module(check.compiler(), build / "lib", job, "BrokenSpec")
        try:
            certify(build, job, graph, "small_live", declarations(graph, "small_live"), spec=True)
        except check.Refusal as error:
            if "no matching spec ranking" not in str(error):
                raise
            print("Rejected changed spec rank with property ranking unchanged")
        else:
            raise SystemExit("accepted a changed spec rank")


if __name__ == "__main__":
    run(*(Path(x).resolve() for x in sys.argv[1:]))
