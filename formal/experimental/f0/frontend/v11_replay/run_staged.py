"""Experimental replay with partial evaluation and one check per state."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v11_stabilization"))
from run_stability import DIRECT, STABILIZATION, run, slices


def modules(model: str, keys: list[str], count: int) -> dict[str, str]:
    tagged, = keys
    route, key = tagged.split(".", 1)
    original = {"response": DIRECT, "stability": STABILIZATION}[route]
    pos, idx = map(int, key.split("."))
    name = json.dumps(model, ensure_ascii=False)
    inputs = f'"graph.json" {name} {pos} {idx}'
    base = original.render(model, [key], count)
    result, join = slices(model, count, "V11JointQuote", "", {}, verb="replayslice",
                          space="Replay", ctx="prepared")
    if original is DIRECT:
        result["Data"] = "import V11JointQuote\n" + base["Data"] + f"""
replaytest prepared := replies% {inputs} "helpers-{key}.json"
theorem sameTest : prepared = Replay.together plan (Response.Direct.row subject chosen) := kernel_rfl%
"""
        result["Proof"] = join + f"""theorem verified : Response.Claim graph {name} subject.base.scope place :=
  Response.Direct.checked (xs := chosen) (ways := ways) source reading ⟨rfl, rfl⟩ starts
    (Replay.split sameTest c_).1 kernel_rfl% (Replay.split sameTest c_).2
"""
    else:
        before, table = result["Data"].rsplit('table "cert.json"', 1)
        result["Data"] = before + f"""def rule := stabilizes% {inputs}
def place : Occurrence := ⟨{pos}, {idx}⟩
theorem reading : Stabilization.read graph {name} subject place = some rule := kernel_rfl%
ranktable "cert.json" "ranks.json"
replaytest prepared := eventuallyAlways% {inputs}
theorem sameTest : prepared = Replay.Graded.together subject rule := kernel_rfl%
""" + table
        join = join.replace("FastC.starts context t_", "FastC.starts context (Replay.Graded.erase t_)")
        result["Proof"] = join + f"""theorem verified : Stabilization.Claim graph {name} subject.base.scope place := by
  obtain ⟨r, steps, rows⟩ := Replay.Graded.split sameTest c_
  exact Stabilization.checked (r := r) source reading ⟨rfl, rfl⟩ starts steps kernel_rfl% rows
"""
    result["Audit"] = base["Audit"]
    return result


STAGED = run.Experiment(
    STABILIZATION.sources | {m: HERE for m in (
        "V11Stage", "V11Joint", "V11Grades", "V11Graded", "V11JointQuote", "V11StageSearch")},
    "proposeStaged", modules)


if __name__ == "__main__":
    build, lean, dump, entry, *models = sys.argv[1:]
    run.replay(build, lean, dump, entry, tuple(models), experiment=STAGED)
