"""Use a single raw fairness action to force each quantified reply."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v11_local_progress"))
from run_local import run, slices


def modules(model: str, keys: list[str], count: int) -> dict[str, str]:
    key, = keys
    pos, idx = map(int, key.split("."))
    name = json.dumps(model, ensure_ascii=False)
    definitions = f"""def chosen := direct% "graph.json" {name} {pos} {idx} "helpers-{key}.json"
def ways : Map Way := routes% "ways.json"
def plan : FairTable.Plan := ⟨subject, FairTable.routing subject ways⟩
def place : Occurrence := ⟨{pos}, {idx}⟩
theorem reading : Response.read graph {name} subject place = some (chosen.map Prod.fst) := kernel_rfl%
"""
    result, join = slices(model, count, "V11DirectQuote", definitions, {
        "good": "Response.Direct.row subject chosen",
    }, verb="slicef", space="FairTable", ctx="plan")
    result["Proof"] = join + f"""theorem verified : Response.Claim graph {name} subject.base.scope place :=
  Response.Direct.checked (xs := chosen) (ways := ways) source reading ⟨rfl, rfl⟩ starts c_ kernel_rfl% good
"""
    result["Audit"] = """import Proof
import V11Audit
#eval auditRoot `verified [`F0.V11.readQ, `F0.V11.Response.read, `F0.V11.Response.Direct.checked] "verified"
"""
    return result


DIRECT = run.Experiment(
    run.RESPONSES.sources | {m: HERE for m in (
        "V11FairTable", "V11Direct", "V11DirectQuote", "V11DirectSearch")},
    "proposeDirect", modules, HERE / "V11DirectControls.lean")


if __name__ == "__main__":
    build, lean, dump, entry, *models = sys.argv[1:]
    run.replay(build, lean, dump, entry, tuple(models), experiment=DIRECT)
