"""Run the unmodified source-only proposer, then compose its proof with symmetry."""
import csv
from pathlib import Path
import re
import subprocess
import sys

from experimental import HEADER, HERE, Tools


def symbolic(tools: Tools, auto: Path, native: Path, d: Path, spec: str) -> str:
    path, model = spec.rsplit("::", 1)
    if not re.fullmatch(r"\w+", model):
        raise ValueError(spec)
    # Each request gets a fresh proof directory. No user-supplied certificates.
    d.mkdir()
    source = Path(path).resolve(strict=True)
    run = subprocess.run(
        [sys.executable, "-B", HERE.parent / "v11_sym/auto/propose.py", auto, d, tools.lean,
         tools.dump, native, f"{source}::{model}"], capture_output=True, text=True)
    (d / "induction.log").write_text(run.stdout + run.stderr)
    with (d / "results.tsv").open() as records:
        [receipt] = csv.DictReader(records, delimiter="\t")
    if receipt["outcome"] != "safe":
        return f'no join ({receipt["outcome"]}, {receipt["kind"]})'
    run.check_returncode()
    [proof] = d.glob("*/proof/*/Proof.olean")
    case = proof.parent
    (case / "Symmetry.lean").write_text(f"""import Proof
import RenameQuote
{HEADER}
example : graph = (inputGraph% "graph.json") := rfl
example : model = "{model}" := rfl

def factors : List Grouping := groupings% "graph.json" "{model}"
theorem supplement : Rename.Supplement graph model factors := Rename.checked kernel_rfl%

theorem joined : ∃ q fs, Rename.read graph model = .ok (q, fs) ∧ fs.map Prod.fst = factors ∧
    q.Safe ∧ Rename.Laws q fs ∧ ∀ f, Rename.Product fs f → Rename.Preserves q f := by
  obtain ⟨plan, _, _, proved⟩ := _root_.result
  first
    | exact Rename.applySafe supplement (scope := F0.V11.coverageOf plan) proved
    | exact Rename.applySafe supplement (safeC_of_safeS proved)
    | exact Rename.applySafe supplement (safeC_of_safeS (safeS_of_safeR proved))
""")
    tools.run(case, "Symmetry")
    (case / "SymmetryAudit.lean").write_text("""import Symmetry
import SymAudit
#eval auditSym `joined [``result, ``F0.V11.Rename.read, ``F0.V11.Rename.symmetric,
  ``F0.V11.Rename.product, ``F0.V11.readC] "joined"
""")
    log = " ".join(tools.run(case, "SymmetryAudit").split())
    if "SYMBOLIC joined: closures 0" not in log or "legacy 0/0, search 0/0" not in log:
        raise RuntimeError(log[:300])
    return "joined by induction"


def main() -> None:
    build, auto, native, out, lean, dump = (Path(x).resolve() for x in sys.argv[1:7])
    tools = Tools(lean, build / "lib", dump, (auto / "lib",))
    out.mkdir(parents=True)
    for i, spec in enumerate(sys.argv[7:]):
        print(spec, symbolic(tools, auto, native, out / str(i), spec), sep="\t", flush=True)


if __name__ == "__main__":
    main()
