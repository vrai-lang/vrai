"""Replay one source request with the existing unsigned temporal checks, outside installed dispatch."""
import json
import re
import subprocess
import sys
from pathlib import Path

from run import ROOT, Lane, checked_rows

HEADER = """import V11TwoQuote
import CanonicalQuote
import TwoStatementV11
namespace F0.V11.ReplayTwo
open TwoStatementV11
set_option Elab.async false
set_option maxRecDepth 65536
def source : Surface.Graph := inputGraph% "g.json"
"""

# Even when all the products pass, a positive claim needs safety, including any
# independent step properties and refinements. No older temporal result is assumed.
SAFETY = """
def states : Tree := tree% "c.cert.json"
theorem starts : c.base.starts.all states.has = true := kernel_rfl%
theorem body : clean c.base states states = true := kernel_rfl%
theorem safety : SafeT source model c.base.scope [] :=
  have t := boundT_of_boundTwo bound
  have r := boundR_of_boundT t
  have s := boundS_of_boundR r
  have cover := inside (c := c.temporal.refined.steps.context) starts body
  have safe : SafeC source model c.base.scope :=
    ⟨_, boundC_of_boundS s, closed_safe starts body⟩
  have steps := safeS s safe cover (show Tree.every _ _ = true from kernel_rfl%)
  (safeT_nil t).mpr
    (safeR r steps cover kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%))
"""

CLAIM = """
def pending := pendingOf source model outcome
def omitted : List SourceDraft.Setting :=
  match prepare source model with
  | .ok (plan, _) => retained plan c.temporal.refined.standings pending c.temporal.standings outcome
  | .error _ => [] -- `bound` and `describes` both require successful preparation.
theorem result : Claim source model (StepStatementV11.scopeOf omitted) [] c.temporal.refined.steps.setting
    c.temporal.refined.standings pending c.temporal.standings (c.judged.map (·.at_)) outcome :=
  claim (coverage := c.base.scope) kernel_rfl% verdict

#eval IO.println ("omitted " ++ (Lean.toJson omitted).compress)
#eval IO.println ("open " ++ (Lean.toJson ((leaves outcome c.temporal.standings).map occurrenceKey)).compress)
end F0.V11.ReplayTwo
"""


def place(key: str) -> str:
    if not re.fullmatch(r"[0-9]+\.[0-9]+", key):
        raise ValueError("invalid occurrence")
    return "⟨" + key.replace(".", ", ") + "⟩"


def proof(model: str, said: dict[str, str]) -> tuple[str, list[str], str]:
    """Prefer a checked violation. Otherwise prove every proposed success together."""
    if not model.isidentifier():
        raise ValueError("invalid model name")
    head = HEADER + f'''def model := "{model}"
def c : TwoContext := two% "g.json" "{model}"
theorem bound : BoundTwo source model c.base.scope c := ⟨kernel_rfl%, rfl⟩
'''
    for key, answer in said.items():
        if answer.startswith("refuted "):
            body = f'''def witness : Loop V := lasso% "c.cert.json" "{key}"
def outcome : Outcome := .refuted {place(key)} witness
theorem verdict : ViolationTwo source model c.base.scope {place(key)} witness :=
  violationTwo bound kernel_rfl%
'''
            return head + body + CLAIM, ["F0.V11.brokenTwo"], f"refuted {key}"
        if answer == "refutedT":
            body = f'''def witness : Loop V := lasso% "c.cert.json" "{key}"
def outcome : Outcome := .older (.refuted {place(key)} witness)
theorem verdict : ViolationT source model c.base.scope {place(key)} witness :=
  violationT (boundT_of_boundTwo bound) kernel_rfl%
'''
            return head + body + CLAIM, ["F0.V11.brokenT"], f"refuted {key}"

    held = [key for key, answer in said.items() if answer == "holds"]
    if not held:
        raise SystemExit("inconclusive: no two-state decision, see search.log")
    older = [key for key, answer in said.items() if answer == "holdsT"]
    positions = f"[{', '.join(map(place, older))}] [{', '.join(map(place, held))}]"
    body = SAFETY + f"def outcome : Outcome := .holds {positions}\n"
    body += f"theorem verdict : SafeTwo source model c.base.scope {positions} :=\n"
    for key in held:
        body += f'  holdsTwo (all := states) (p := proofs% "c.cert.json" "{key}") bound (\n'
    body += "  safeTwo_nil bound (\n"
    for key in older:
        body += f'  holdsT (all := states) (p := proof% "c.cert.json" "{key}") (boundT_of_boundTwo bound) (\n'
    body += "  safety" + ") starts body kernel_rfl%" * len(older) + ")"
    body += ") starts body kernel_rfl%" * len(held) + "\n"
    checks = ["F0.V11.holdsTwo"] + (["F0.V11.holdsT"] if older else [])
    ordered = sorted(older + held, key=lambda key: tuple(map(int, key.split("."))))
    return head + body + CLAIM, checks, "holds " + " ".join(ordered)


def request(lane: Lane, folder: Path, entry: str, model: str) -> list[str]:
    folder.mkdir()
    graph = subprocess.run([lane.dump, entry], cwd=ROOT, capture_output=True, check=True, timeout=60)
    (folder / "g.json").write_bytes(graph.stdout)
    said, lines = lane.search(folder, "g.json", model, "c.cert.json", seconds=90, siblings=True)
    (folder / "search.log").write_text("\n".join(lines) + "\n")
    if "reader\tfamily" in lines:
        # Per-occurrence results only. No TwoStatementV11 claim covers family fairness.
        rows = checked_rows(lane, folder, entry, model, said, lines, family=True)
        decisions = {}
        for _, key, result in rows:
            if key not in said or result != f"{said[key]}, checked":
                raise RuntimeError(f"inconclusive at {key}: {result}")
            decisions[key] = said[key].split()[0].removesuffix("T")
        keys = [line.split("\t")[1] for line in lines if line.startswith("property\t")]
        return [*(f"family {decisions[k]} {k}" for k in keys if k in decisions),
                "open " + json.dumps([k for k in keys if k not in decisions])]
    text, checks, decision = proof(model, said)
    code, output = lane.compile(folder, "Request", text, seconds=240)
    if code:
        raise RuntimeError(output)
    needs = ["TwoStatementV11.claim", "F0.V11.readTwo", "F0.V11.pairing", *checks]
    audit = lane.audit(folder, "RequestAudit", ["Request"], {"F0.V11.ReplayTwo.result": needs})
    if audit[0][1] != "ok":
        raise RuntimeError(audit)
    return [decision, *[s for s in output.splitlines() if s.startswith(("omitted ", "open "))]]


if __name__ == "__main__":
    lane = Lane(sys.argv[1:5])
    lane.library()
    print(*request(lane, lane.out / "request", *sys.argv[5:]), sep="\n")
