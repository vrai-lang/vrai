"""Compare a small completed representative search to Spock, outside the proof."""
import json
from pathlib import Path
import subprocess
import sys

from experimental import HEADER, HERE, Tools, prove
from prove import ENGINE_SECONDS


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    source = HERE / "Pairs.spock"
    model_name = "grid"
    outcome = prove(tools, out, f"{source}::{model_name}", join=True)
    assert outcome.startswith("joined safe\t"), outcome
    states = int(outcome.split("\t")[1])
    # The raw tree size sets a bound on the number of iterations in this
    # control. It is never evidence of closure or of a representative count.
    (out / "Keys.lean").write_text(f"""import Joined
import RenameKeys
{HEADER}
open F0.V11.Rename

def rounds : Nat := {states}
def counted : Nat := match Rename.read graph model with
  | .ok (q, fs) => (layer q (keyOf fs) rounds).length
  | .error _ => 0

#eval _root_.counted
""")
    count = int(tools.run(out, "Keys"))
    (out / "Reduction.lean").write_text(f"""import Keys
{HEADER}
open F0.V11.Rename

def finished (q : Program) (fs : List Factor) : Bool :=
  let key := keyOf fs
  let vs := layer q key rounds
  closedKeys q key vs && decide (vs.length = {count}) &&
    !closedKeys q key (layer q key 0) && leavesStart q

theorem evidence : (match Rename.read graph model with
    | .ok (q, fs) => finished q fs
    | .error _ => false) = true := kernel_rfl%

theorem reduced : ∃ q fs, Rename.read graph model = .ok (q, fs) ∧
    fs.map Prod.fst = names ∧
    (layer q (keyOf fs) rounds).length = {count} ∧
    closedKeys q (keyOf fs) (layer q (keyOf fs) 0) = false ∧
    (∀ z, ¬ Separates q fs (fun _ => z)) ∧
    ∀ d, (∃ x, Reached q x ∧ q.diagnostic x = d) ↔
      ∃ y ∈ layer q (keyOf fs) rounds, q.diagnostic y = d := by
  obtain ⟨_, q, fs, link, label, _, laws, _⟩ := joined
  have e := evidence
  rw [link] at e
  change finished q fs = true at e
  simp only [finished, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at e
  exact ⟨q, fs, link, label, e.1.1.2, e.1.2, badKey laws e.2, layer_observations laws e.1.1.1⟩
""")
    tools.run(out, "Reduction")
    tools.audit(out, "Reduction", "reduced", "Rename.observations", "Rename.key_image", "Rename.badKey")
    checked = subprocess.check_output(
        [spock, "check", source, "--model", model_name, "--no-cache", "--json"], timeout=ENGINE_SECONDS
    )
    report = json.loads(checked)
    assert report["outcome"]["kind"] == "ok", report
    assert report["distinct"] == count < states, (states, count, report)
    print(f"certificate states {states}, retained {count}, Spock distinct {report['distinct']}")


if __name__ == "__main__":
    main()
