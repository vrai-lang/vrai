"""One constrained safety table for all the requested live duties."""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v11_recurrence"))
import run
from run import check


def modules(model: str, keys: list[str], count: int) -> dict[str, str]:
    name = json.dumps(model, ensure_ascii=False)
    depth = 0
    while count > 32 * 2**depth and depth < check.DEPTH:
        depth += 1
    paths = check.turns(depth)
    parents = [p for d in reversed(range(depth)) for p in check.turns(d)]
    options = run.OPTIONS + "open F0.V11.LocalProgress\n"
    data = f"""import V11LocalProgress
import V11ConfinedQuote
import V11TemporalSplit
import V11Slice
import CanonicalQuote
{options}
def graph : Surface.Graph := inputGraph% "graph.json"
def subject : ConfinedContext := confined% "graph.json" {name}
def context : Context := subject.context
theorem source : BoundQ graph {name} subject.base.scope subject := ⟨kernel_rfl%, rfl⟩
table "cert.json"
"""
    result = {"Data": data}
    # Recompute the slot of every raw successor from the source and the
    # enumerated table. The kernel checks each slot, including exclusions.
    result["Places"] = f"""import Data
import V11Hint
run_cmd do F0.V11.Hint.writeSlotsOf context {depth} 0 {len(paths)}
"""
    join = "".join(f"import Part{p}\n" for p in paths) + options
    for p in paths:
        result["Part" + p] = ("import Data\n" + options +
            f'slicec "slots_{p}.json" "{p}"\n'
            f'theorem good{p} : t_{p}.every (LocalProgress.row subject) = true := kernel_rfl%\n')
    for p in parents:
        join += (f"theorem c_{p} : FastC.Covered context t_ t_{p} := FastC.Covered.node c_{p}0 s_{p} c_{p}1\n"
                 f"theorem good{p} : EachState (LocalProgress.row subject) t_{p} := "
                 f"EachState.node good{p}0 (kernel_rfl% : LocalProgress.row subject v_{p} = true) good{p}1\n")
    positions = ", ".join(f"⟨{k.replace('.', ', ')}⟩" for k in keys)
    result["Proof"] = join + f"""theorem starts : FastC.starts context t_ (starts% "starts.json") = true := kernel_rfl%
theorem verified : SafeQ graph {name} subject.base.scope [{positions}] :=
  LocalProgress.checked source rfl ⟨rfl, rfl⟩ starts c_ kernel_rfl% good
"""
    result["Audit"] = """import Proof
import V11Audit
#eval auditRoot `verified [`F0.V11.readQ, `F0.V11.SafeQ, `F0.V11.LocalProgress.checked] "verified"
"""
    return result


LOCAL = run.Experiment(
    {m: run.HERE for m in ("V11Recurrence", "V11RecurrenceCert")} |
    {m: HERE for m in ("V11LocalProgress", "V11LocalSearch")},
    "proposeLocal", modules, together=True)


if __name__ == "__main__":
    build, lean, dump, entry, *models = sys.argv[1:]
    run.replay(build, lean, dump, entry, tuple(models), experiment=LOCAL)
