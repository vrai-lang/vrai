"""Replay source-only experimental history induction and rejection controls, without issuing a CLI verdict."""
import subprocess
import sys
from pathlib import Path

from controls import Rule, rule
from run import HERE, Lane, PLACES, ROOT

MUTATIONS = (
    Rule("wrong first bit", "V11PastSym", "a.allows (f.first a.atom)",
         "a.allows (f.next a.atom true .leaf)", "begin_sound"),
    Rule("skip stutter", "V11PastSym", "fun a => .ok (advance f a a true)",
         "fun _ => .ok true", "stutter_sound"),
    Rule("late update", "V11PastSym", "f.next b.atom same m", "f.next a.atom same m", "advance_sound"),
)

# Expected results are test oracles only. The proposer reads one exported graph and its model name.
CASES = (
    ("signed_release", "reviewed_release", 1),
    ("shipping_history", "signed_orders", 1),
    ("previous", "first_weak", 1),
    ("previous", "stutter_distinct", 1),
    ("induction", "switch_history", 4),
)
REJECT = (
    ("signed_release", "unsigned_release", "reviewed_release"),
    ("shipping_history", "missing_signoff", "signed_orders"),
    ("previous", "first_strong", "first_weak"),
    ("previous", "stutter_strong", "stutter_distinct"),
    ("previous", "stutter_weak", "stutter_distinct"),
)

DATA = """import V11PastBind
import SymRead
import CanonicalQuote
set_option Elab.async false
set_option maxRecDepth 65536
open F0.V11 F0.V11.Sym F0.V11.Loads F0.V11.PastInduct

def graph : Surface.Graph := inputGraph% "graph.json"
def model := "MODEL"
def context : Context := contextStub% "graph.json" "MODEL"
def place : Nat := initPlace% "graph.json" "MODEL"
def asked : List Filter := asked% "graph.json" "MODEL"
def js : List JudgedP := (timely graph model).toOption.getD []
def hint : Hint := sym% "safety.json" "hint"
def proofs : List PastInduct.Proof := sym% "bits.json" "proofs"
"""

RESULT = """
def frames : List Frame := sym% "safety.json" "startFrames"
def start : Cert Landing := sym% "safety.json" "start"
def subs : Subs Landing := sym% "safety.json" "startSubs"
def pick : List Pick := sym% "safety.json" "pick"
def step : StepCert := sym% "safety.json" "step"

theorem count : js.length = COUNT := kernel_rfl%
theorem around : AroundC graph model context place := aroundC asked kernel_rfl% fun _ => kernel_rfl%
theorem result : SafeP graph model context.base.scope [] (js.map (·.at_)) :=
  PastInduct.safeP (js := js) (frames := frames) (cert := start) (subs := subs) (pick := pick)
    (t := step) (proofs := proofs) hint around kernel_rfl% kernel_rfl% kernel_rfl%
    (stepFree_sound kernel_rfl%) (refineFree_sound kernel_rfl%) kernel_rfl% kernel_rfl%
"""

AUDIT = """import Lean.Elab.Command
import Replay
import SymAudit
#eval auditSym `result [`F0.V11.readP, `F0.V11.timely, `F0.V11.memo_sat,
  `F0.V11.PastInduct.stutter_sound, `F0.V11.PastInduct.transition_sound,
  `F0.V11.PastInduct.begin_sound] "result"
"""

REFUSAL = """
theorem count : js.length = 1 := kernel_rfl%
theorem refused : zipAll (PastInduct.verify context hint place) js proofs = false := kernel_rfl%
"""


def compile_lean(lane: Lane, directory: Path, name: str, source: str) -> None:
    code, log = lane.compile(directory, name, source)
    if code:
        raise SystemExit(f"{directory.name}/{name} failed\n{log}")
    if log:
        print(log, flush=True)


def main() -> None:
    lane = Lane(sys.argv[1:])
    for name in ("V11Past", "V11PastCert", "V11PastInduct", "V11PastSym", "V11PastBind", "V11PastPropose"):
        print(f"building {name}", flush=True)
        compile_lean(lane, lane.lib, name, (HERE / f"{name}.lean").read_text())
    writer = lane.lib / "Safety.lean"
    writer.write_text("import SymHint\ndef main := F0.V11.Sym.Make.main\n")
    for file, model, count in CASES:
        d = lane.out / model
        d.mkdir()
        if file in PLACES:
            lane.export(d, file, "graph.json")
        else:
            path = (HERE / "controls" / f"{file}.spock").relative_to(ROOT)
            (d / "graph.json").write_bytes(subprocess.run(
                [lane.dump, path], cwd=ROOT, check=True, capture_output=True, timeout=60).stdout)
        for program, args in ((writer, ["graph.json", model, "safety.json"]),
                              (lane.lib / "V11PastPropose.lean", ["bits.json"])):
            subprocess.run([lane.lean, "-j1", "--run", program, "graph.json", model, *args],
                           cwd=d, env=lane.environment(d), check=True, timeout=600)
        compile_lean(lane, d, "Replay", DATA.replace("MODEL", model) + RESULT.replace("COUNT", str(count)))
        compile_lean(lane, d, "Audit", AUDIT)
        print(f"{file}::{model} checked {count}", flush=True)
    for file, model, donor in REJECT:
        d = lane.out / model
        d.mkdir()
        lane.export(d, file, "graph.json")
        for name in ("safety.json", "bits.json"):
            (d / name).write_bytes((lane.out / donor / name).read_bytes())
        compile_lean(lane, d, "Refusal", DATA.replace("MODEL", model) + REFUSAL)
        print(f"{file}::{model} rejected transferred certificate", flush=True)
    for mutation in MUTATIONS:
        for name, status, detail in rule(lane, mutation, HERE):
            print(name, status, detail, flush=True)
            if status != "ok":
                raise SystemExit(1)


if __name__ == "__main__":
    main()
