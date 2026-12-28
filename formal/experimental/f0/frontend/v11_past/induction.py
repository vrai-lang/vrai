"""Replay source-only experimental history induction and rejection controls, without issuing a CLI verdict."""
import subprocess
import sys
from pathlib import Path

from controls import Rule, rule
from run import HERE, Lane, PLACES, ROOT

MUTATIONS = (
    Rule("wrong first bit", "V11PastSym", "a.allows f (f.first a.atom)",
         "a.allows f (f.next a.atom true .leaf)", "begin_sound"),
    Rule("skip stutter", "V11PastSym", "fun a => advance f a a (fun _ => .ok true)",
         "fun _ => .ok true", "stutter_sound"),
    Rule("direct step uses destination for previous", "V11PastSym", "f.first a.atom)))",
         "f.first b.atom)))", "advance_sound"),
    Rule("assume destination stutter", "V11PastSym", "!a.diagonal f || b.allows",
         "!a.diagonal f || !b.diagonal f || b.allows", "advance_sound"),
    Rule("drop the true history when the update depends on it", "V11PastInduct",
         "else fork l r", "else [.node (update false) l r]", "outcome_mem"),
    Rule("ignore previous distinct", "V11PastInduct", ".prevDistinct _ => true",
         ".prevDistinct _ => false", "next_independent"),
    Rule("late update", "V11PastSym", "b.allows f (f.next b.atom d m)",
         "b.allows f (f.next a.atom d m)", "advance_sound"),
)

# Expected results are test oracles only. The proposer reads one exported graph and its model name.
CASES = (
    ("induction", "copy_history", 5),
    ("induction", "clear_history", 5),
    ("induction", "copy_distinct", 1),
    ("stays", "low_levels", 5),
    ("previous", "steady", 5),
    ("induction", "switch_history", 6),
    ("induction", "nested_history", 5),
    ("history_idioms", "clean_native", 4),
    ("history_idioms", "unhold_ship_native", 1),
    ("signed_release", "reviewed_release", 1),
    ("shipping_history", "signed_orders", 1),
    ("previous", "first_weak", 1),
    ("previous", "stutter_distinct", 1),
)
REJECT = (
    ("induction", "clear_distinct", "copy_distinct"),
    ("stays", "high_start", "low_levels"),
    ("stays", "high_step", "low_levels"),
    ("induction", "stutter_breaks", "switch_history"),
    ("induction", "repeated_stutter_breaks", "switch_history"),
    ("induction", "dark_start", "nested_history"),
    ("history_idioms", "skip_native", "clean_native"),
    ("history_idioms", "revise_ready_native", "clean_native"),
    ("history_idioms", "ship_held_native", "clean_native"),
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
def proofs : List PastInduct.Proof := sym% "safety.json" "proofs"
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
    kernel_rfl% (refineFree_sound kernel_rfl%) kernel_rfl% kernel_rfl%
"""

AUDIT = """import Lean.Elab.Command
import Replay
import SymAudit
#eval auditSym `result [`F0.V11.readP, `F0.V11.timely, `F0.V11.memo_sat,
  `F0.V11.PastInduct.stutter_sound, `F0.V11.PastInduct.transition_sound,
  `F0.V11.PastInduct.begin_sound, `F0.V11.PastInduct.local_next,
  `F0.V11.PastInduct.next_independent] "result"
"""

REFUSAL = """
theorem count : js.length = 1 := kernel_rfl%
theorem unproved : proofs.length = 0 := kernel_rfl%
def donor : List PastInduct.Proof := sym% "donor.json" "proofs"
theorem available : donor.isEmpty = false := kernel_rfl%
theorem refused : donor.any (fun p => zipAll (PastInduct.verify context hint place) js [p]) = false :=
  kernel_rfl%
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
    writer.write_text("import V11PastPropose\ndef main := F0.V11.PastInduct.Propose.run\n")
    for file, model, expected in CASES + REJECT:
        d = lane.out / model
        d.mkdir()
        if file in PLACES:
            lane.export(d, file, "graph.json")
        else:
            path = (HERE / "controls" / f"{file}.spock").relative_to(ROOT)
            (d / "graph.json").write_bytes(subprocess.run(
                [lane.dump, path], cwd=ROOT, check=True, capture_output=True, timeout=60).stdout)
        subprocess.run([lane.lean, "-j1", "--run", writer, "graph.json", model, "safety.json"],
                       cwd=d, env=lane.environment(d), check=True, timeout=600)
        data = DATA.replace("MODEL", model)
        if isinstance(expected, int):
            compile_lean(lane, d, "Replay", data + RESULT.replace("COUNT", str(expected)))
            compile_lean(lane, d, "Audit", AUDIT)
            if model == "clear_history":
                # A proof that never splits on ID equality works for both updates.
                (d / "copy.json").write_bytes((lane.out / "copy_history" / "safety.json").read_bytes())
                compile_lean(lane, d, "Unsplit", """import Replay
open F0.V11 F0.V11.Sym F0.V11.PastInduct
def copied : List PastInduct.Proof := sym% "copy.json" "proofs"
theorem unsplit : zipAll (PastInduct.verify context hint place) js copied = true := kernel_rfl%
""")
            print(f"{file}::{model} checked {expected}", flush=True)
        else:
            (d / "donor.json").write_bytes((lane.out / expected / "safety.json").read_bytes())
            compile_lean(lane, d, "Refusal", data + REFUSAL)
            print(f"{file}::{model} no proof, rejected each transferred certificate", flush=True)
    compile_lean(lane, lane.out / "clean_native", "Steps", """import Replay
theorem realSteps : F0.V11.PastInduct.noSteps graph "clean" = false := kernel_rfl%
""")
    for mutation in MUTATIONS:
        for name, status, detail in rule(lane, mutation, HERE):
            print(name, status, detail, flush=True)
            if status != "ok":
                raise SystemExit(1)


if __name__ == "__main__":
    main()
