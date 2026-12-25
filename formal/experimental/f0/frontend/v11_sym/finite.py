"""The finite route on a small model, for the controls that compare it with the symbolic one.

`explore` runs the search of v11, which is untrusted. `agree` lets the kernel prove from the state set of that search
the very statement that the symbolic proof of the same model has.
"""
import os
import subprocess
from typing import Any

from slots import MEMORY

LIMIT = 2000


def explore(model: Any, graph: str = "graph.json", cert: str = "finite.json") -> tuple[str, dict[str, list[str]]]:
    """The kind of the outcome, and every line of the search by its key."""
    refines = model.maps is not None
    (model.dir / "Run.lean").write_text(
        "import V11RefineSearch\ndef main := F0.V11.Search.mainR\n" if refines else
        "import V11Search\ndef main := F0.V11.Search.main\n")
    command = [model.paths["lean"], "-j1", "--run", "Run.lean", graph, model.row["model"], str(LIMIT)]
    done = subprocess.run([*command, cert] if refines else command, cwd=model.dir, capture_output=True, text=True, timeout=600,
                          env=dict(os.environ, LEAN_PATH=str(model.paths["build"] / "lib")))
    if not refines and (model.dir / "cert.json").exists():
        (model.dir / "cert.json").rename(model.dir / cert)
    lines = [x.split("\t") for x in (done.stdout + done.stderr).strip().splitlines()]
    return lines[-1][0], {x[0]: x[1:] for x in lines}


def agree(model: Any, header: str) -> None:
    """Prove the statement of the symbolic proof again, by the state set."""
    at = f'"graph.json" "{model.row["model"]}"'
    if model.maps:
        # A model with constraints needs the states that they admit, and one without them has all.
        safe = """safeR (all := finite_states) finite_bound
    (safeS_of_safeC (boundS_of_boundR finite_bound)
      (F0.V11.safeC (all := finite_states) (boundC_of_boundS (boundS_of_boundR finite_bound)) kernel_rfl%
        (show Tree.every _ _ = true from kernel_rfl%)) fun e _ => StepContext.judge_nil rfl e)
    (insideC (all := finite_states) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)) kernel_rfl%
    (show Tree.every _ _ = true from kernel_rfl%)""" if model.row["constraints"] != "-" else """closedR
    (all := finite_states) finite_bound ⟨kernel_rfl%, kernel_rfl%⟩ kernel_rfl%
    (show clean _ _ _ = true from kernel_rfl%) kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%)"""
        text = f"""def finite : RefineContext := refine% {at}
theorem finite_bound : BoundR graph model .finite scope finite := ⟨kernel_rfl%, kernel_rfl%⟩
theorem finite_safe : SafeR graph model .finite scope := F0.V11.{safe}
theorem finite_claimed : {model.statement("(RefineStatementV11.pendingOf graph model .finite .safe)")} :=
  RefineStatementV11.claim (coverage := scope) kernel_rfl% finite_safe
theorem finite_result : {model.statement()} := none_open ▸ finite_claimed
"""
    elif model.row["constraints"] == "-":  # `startsC` refuses a model without constraints
        text = f"""def finite : Program := program% {at}
theorem finite_bound : F0.V11.Bound graph model scope finite := ⟨kernel_rfl%, kernel_rfl%⟩
theorem finite_result : {model.statement()} :=
  claim (coverage := scope) kernel_rfl% (safeC_of_safe (F0.V11.safe (all := finite_states) finite_bound
    kernel_rfl% (show F0.V11.clean _ _ _ = true from kernel_rfl%)))
"""
    else:
        text = f"""def finite : Context := ⟨program% {at}, filters% {at}⟩
theorem finite_bound : BoundC graph model scope finite := ⟨kernel_rfl%, kernel_rfl%⟩
theorem finite_result : {model.statement()} :=
  claim (coverage := scope) kernel_rfl% (F0.V11.safeC (all := finite_states) finite_bound
    kernel_rfl% (show Tree.every _ _ = true from kernel_rfl%))
"""
    (model.dir / "Finite.lean").write_text(f"""import Proof
import V11ConstrainCert
import V11RefineCert
import V11RefineQuote
import CanonicalQuote
{header}
def finite_states : Tree := tree% "finite.json"
{text}""")
    model.run("Finite", ["-DwarningAsError=true", "-o", "Finite.olean", "Finite.lean"], MEMORY)
