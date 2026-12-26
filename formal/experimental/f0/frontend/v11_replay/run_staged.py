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
    if original is DIRECT:
        read = f'replies% {inputs} "helpers-{key}.json"'
        row = "Response.Direct.row subject chosen"
        claim = "Response.Claim"
        prove = "Response.Direct.checked (xs := chosen) (ways := ways)"
    else:
        read = f"eventuallyAlways% {inputs}"
        row = "Stabilization.row subject rule"
        claim = "Stabilization.Claim"
        prove = "Stabilization.checked (r := heights)"
    base = original.render(model, [key], count)
    result, join = slices(model, count, "V11JointQuote", "", {}, verb="replayslice",
                          space="Replay", ctx="prepared")
    result["Data"] = "import V11JointQuote\n" + base["Data"] + f"""
replaytest prepared := {read}
theorem sameTest : prepared = Replay.together plan ({row}) := kernel_rfl%
"""
    result["Proof"] = join + f"""theorem verified : {claim} graph {name} subject.base.scope place :=
  {prove} source reading ⟨rfl, rfl⟩ starts (Replay.split sameTest c_).1 kernel_rfl% (Replay.split sameTest c_).2
"""
    result["Audit"] = base["Audit"]
    return result


STAGED = run.Experiment(
    STABILIZATION.sources | {m: HERE for m in (
        "V11Stage", "V11Joint", "V11JointQuote", "V11StageSearch")},
    "proposeStaged", modules)


if __name__ == "__main__":
    build, lean, dump, entry, *models = sys.argv[1:]
    run.replay(build, lean, dump, entry, tuple(models), experiment=STAGED)
