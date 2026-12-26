"""Check all instances of a quantified eventually-always occurrence."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v11_direct_response"))
from run_direct import DIRECT, run, slices


def modules(model: str, keys: list[str], count: int) -> dict[str, str]:
    key, = keys
    pos, idx = map(int, key.split("."))
    name = json.dumps(model, ensure_ascii=False)
    definitions = f"""def rule := stabilizes% "graph.json" {name} {pos} {idx}
def heights : Map Nat := ranks% "ranks.json"
def plan : FairTable.Plan := ⟨subject, Stabilization.descends subject heights⟩
def place : Occurrence := ⟨{pos}, {idx}⟩
theorem reading : Stabilization.read graph {name} subject place = some rule := kernel_rfl%
"""
    result, join = slices(model, count, "V11StabilizationQuote", definitions, {
        "good": "Stabilization.row subject rule",
    }, verb="slicef", space="FairTable", ctx="plan")
    result["Proof"] = join + f"""theorem verified : Stabilization.Claim graph {name} subject.base.scope place :=
  Stabilization.checked (r := heights) source reading ⟨rfl, rfl⟩ starts c_ kernel_rfl% good
"""
    result["Audit"] = """import Proof
import V11Audit
#eval auditRoot `verified [`F0.V11.readQ, `F0.V11.Stabilization.read, `F0.V11.Stabilization.checked] "verified"
"""
    return result


STABILIZATION = run.Experiment(
    DIRECT.sources | {"V11LocalProgress": HERE.parent / "v11_local_progress"} |
    {m: HERE for m in ("V11Stabilization", "V11StabilizationCert", "V11StabilizationQuote",
                       "V11StabilizationSearch")},
    "proposeStability", modules, HERE / "V11StabilizationControls.lean")


if __name__ == "__main__":
    build, lean, dump, entry, *models = sys.argv[1:]
    run.replay(build, lean, dump, entry, tuple(models), experiment=STABILIZATION)
