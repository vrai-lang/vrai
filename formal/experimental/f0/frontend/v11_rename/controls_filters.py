"""Exercise admissions on both sides of a state constraint."""
from pathlib import Path
import json
import subprocess
import sys

from controls import engine
from experimental import HERE, Tools
from filtered import filtered
from prove import ENGINE_SECONDS


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    source = (HERE / "Pairs.spock").read_text().replace(
        "symmetry =", "constraints = [Grid::small, Grid::allowed];\n    symmetry ="
    ).replace("    fn small", """    fn allowed(self) -> Bool {
        self.marked.len() <= 1
    }

    fn small""")
    for case, old, new, response in [
        ("boundary", "", "", "ok"),
        ("asymmetric", "self.marked.len() <= 1", "!((r1, c1) in self.marked)", "can't name atoms"),
    ]:
        request = out / f"{case}.spock"
        request.write_text(source.replace(old, new))
        if response == "ok":
            run = subprocess.check_output(
                [spock, "check", request, "--model", "grid", "--no-cache", "--json"], timeout=ENGINE_SECONDS
            )
            report = json.loads(run)
            assert report["outcome"]["kind"] == "ok" and report["distinct"] == 2, report
        else:
            engine(spock, request, "grid", response)
        d = out / case
        outcome = filtered(tools, d, f"{request}::grid", join=True)
        if case == "boundary":
            assert outcome == "joined safe\t5", outcome
        else:
            assert outcome.startswith("refused no derivation"), outcome
            (d / "Counter.lean").write_text("""import Result
import RenameBoundaryCounter
open F0.V11
theorem asymmetric : ∃ c fs, Rename.readFiltered graph model = .ok (c, fs) ∧
    ¬ (∀ a ∈ fs, Rename.FilterLaw c a.2.1 a.2.2) :=
  Rename.boundaryCounter kernel_rfl%
""")
            tools.run(d, "Counter")
        print(case, outcome, flush=True)


if __name__ == "__main__":
    main()
