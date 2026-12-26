"""Experimental symbolic replay for composed source graphs. It issues no CLI receipt."""
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "cli"))
import check  # noqa: E402

DATA = """import ComposeInduct
import CanonicalQuote
import SymRead
set_option Elab.async false
set_option maxRecDepth 65536
open F0.V11 F0.V11.Sym F0.V11.Loads

def original : Surface.Graph := inputGraph% "graph.json"
def model := "MODEL"
def flat : Import.Flat := flat% "graph.json" "MODEL"
def normal : Compose.Normal := flatComposed% "graph.json" "MODEL"
def data : Composed.Subject := subjectOf% "graph.json" "MODEL"
def context := data.context
def graph := normal.graph
def frames : List Frame := sym% "cert.json" "startFrames"
def start : Cert Landing := sym% "cert.json" "start"
def subs : Subs Landing := sym% "cert.json" "startSubs"
def pick : List Pick := sym% "cert.json" "pick"
def step : StepCert := sym% "cert.json" "step"
"""

PLAIN = """
def hint : Hint := sym% "cert.json" "hint"
"""

EDGES = """
def judged : Judged := stepTable% "graph.json" "MODEL"
def hint := { (sym% "cert.json" "hint" : Hint) with steps := judged.table.prog }
def table : Cert Landing := sym% "cert.json" "table"
def tablePick : List Pick := sym% "cert.json" "tablePick"
def tableSubs : Subs Landing := sym% "cert.json" "tableSubs"
def edges : EdgeCert := sym% "cert.json" "edges"

theorem properties : AroundS graph model judged := fun _ => kernel_rfl%
theorem numbers : numbered 0 judged.setting.names judged.preds = some judged.properties := kernel_rfl%
theorem tableStarts : startCheck judged.states anything judged.place [] table tablePick tableSubs = true :=
  kernel_rfl%
theorem kept : edgeCheck context hint judged.properties edges = true := kernel_rfl%
"""

SAFETY = """
theorem around : AroundC graph model context data.place := aroundC data.filters kernel_rfl% fun _ => kernel_rfl%
theorem starts : startCheck context hint data.place frames start pick subs = true := kernel_rfl%
theorem steps : stepCheck context hint step = true := kernel_rfl%
"""

CLAIM = """
theorem inner :
    RefineStatementV11.Claim graph model .finite (StepStatementV11.scopeOf data.omitted)
      (SourceStatementV11.slots data.filters) data.steps data.standings
      (RefineStatementV11.pendingOf graph model .finite .safe) .safe :=
  RefineStatementV11.claim (coverage := context.base.scope) kernel_rfl% safety

theorem result :
    ComposeStatementV11.ImportClaim original model .finite flat.items flat.origins flat.copies
      normal.generic.idle normal.bindings (StepStatementV11.scopeOf data.sourceOmitted)
      data.sourceConstraints data.sourceSteps data.sourceStandings [] .safe := by
  obtain ⟨raw, states, _, _⟩ := Sym.begun hint around rfl starts
  obtain ⟨r, bound⟩ := Composed.bind (g := flat.graph) (n := normal) (coverage := data.coverage)
    (c := context) (raw := raw) kernel_rfl% states kernel_rfl% kernel_rfl% kernel_rfl% inner
  have empty : ComposeStatementV11.pendingOf normal model .finite .safe = [] := kernel_rfl%
  apply ComposeStatementV11.import_flat (n := flat) kernel_rfl%
  rw [← empty]
  exact ComposeStatementV11.claim bound inner kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%
"""

REPORT = """
#eval IO.println (Lean.Json.compress (Lean.Json.mkObj [
  ("omitted", Lean.toJson data.sourceOmitted),
  ("constraints", Lean.toJson data.sourceConstraints),
  ("step_properties", Lean.toJson (data.sourceSteps.map (·.position))),
  ("requests", Lean.toJson data.sourceStandings.length),
  ("handlers", Lean.toJson (normal.bindings.map (·.handler))),
  ("instances", Lean.toJson (normal.generic.instances.map (·.name)))]))
"""


def replay(model: str, edges: bool, count: int) -> str:
    """Only the shape of the proof comes from the writer. Check the whole request list even if empty."""
    if not re.fullmatch(r"\w+", model):
        raise ValueError("invalid model identifier")
    text = DATA + (EDGES if edges else PLAIN) + SAFETY
    for i in range(count):
        text += f"""
def target{i} : Refined := requestOf% "graph.json" "MODEL" {i}
def map{i} : MapCert := sym% "cert.json" "map{i}"
theorem holds{i} : MapCheck context hint data.place target{i} map{i} := by
  constructor <;> unfold Whole <;> exact kernel_rfl%
"""
    maps = ".nil"
    for i in reversed(range(count)):
        maps = f"(.cons map{i} holds{i} {maps})"
    targets = ", ".join(f"target{i}" for i in range(count))
    proof = ("Sym.safeSR hint around rfl starts steps anything properties numbers tableStarts rfl kept" if edges else
             "Sym.safeR hint (stepFree_sound (g := graph) (m := model) kernel_rfl%) around rfl starts steps")
    text += f"""
theorem requests : AroundR graph model .finite data.standings [{targets}] := aroundR kernel_rfl%
theorem safety : SafeR graph model .finite context.base.scope := {proof} requests {maps}
"""
    return (text + CLAIM).replace("MODEL", model)


@dataclass(frozen=True)
class Tools:
    build: Path
    out: Path
    lean: Path
    dump: Path
    spock: Path

    def export(self, source: Path) -> bytes:
        return subprocess.run([self.dump, f"{source.parent.name}/{source.name}"], cwd=source.parent.parent,
                              capture_output=True, check=True, timeout=90).stdout

    def propose(self, job: Path, model: str) -> None:
        command = [self.lean, "-j1", "-s65536", "--run", HERE / "ComposePropose.lean",
                   "graph.json", model, "cert.json", *check.SETTINGS]
        code, cost = check.limited(command, check.WRITER_SECONDS, 20 * check.WRITER_SECONDS, job / "writer.log",
                                   job, dict(os.environ, LEAN_PATH=str(self.build / "lib")), check.WRITER_MEMORY)
        check.spend(job, "writer", cost)
        if code:
            reason = (job / "writer.log").read_text().strip()
            if "uncaught exception: " not in reason:
                raise RuntimeError(reason)
            raise check.Refusal(reason.partition("uncaught exception: ")[2])

    def prove(self, job: Path, model: str) -> dict:
        cert = json.loads((job / "cert.json").read_bytes())
        edges = "setting" in cert
        (job / "Replay.lean").write_text(replay(model, edges, len(cert["requests"])))
        check.compile_module(self.lean, self.build / "lib", job, "Replay")
        extra = " ++ edgeTable" if edges else ""
        (job / "Inspect.lean").write_text(f"""import Replay
import SymAudit
#eval auditSym `result ([``F0.V11.Import.flatten, ``F0.V11.Compose.compose, ``F0.V11.Compose.BoundQ,
  ``ComposeStatementV11.claim, ``ComposeStatementV11.import_flat] ++ refineNeeds{extra}) "result"
""" + REPORT)
        check.compile_module(self.lean, self.build / "lib", job, "Inspect")
        return json.loads((job / "Inspect.log").read_text().splitlines()[-1])

    def compare(self, job: Path, source: Path, model: str) -> tuple[str, int]:
        run = subprocess.run([self.spock, "check", source.name, "--model", model, "--json", "--no-cache"],
                             cwd=source.parent, capture_output=True, timeout=check.WRITER_SECONDS)
        (job / "engine.jsonl").write_bytes(run.stdout)
        (job / "engine.log").write_bytes(run.stderr)
        records = [json.loads(line) for line in run.stdout.splitlines() if line.startswith(b"{")]
        [result] = [r for r in records if "outcome" in r]
        if self.export(source) != (job / "graph.json").read_bytes():
            raise RuntimeError("source changed during comparison")
        kind = result["outcome"]["kind"]
        if result["model"] != model or result["spec"] != source.name:
            raise RuntimeError("engine checked another request")
        # A met `expect` can make the command succeed on a counterexample.
        # Always compare the raw outcome. Only an unqualified `ok` can agree with a proof.
        if run.returncode not in (0, 1) or (kind == "ok" and run.returncode):
            raise RuntimeError(f"engine exited with {run.returncode}: {kind}")
        if result["unchecked"] or not result["distinct"]:
            raise RuntimeError("no complete, nonempty check by the engine")
        return kind, result["distinct"]

    def attempt(self, job: Path, source: Path, model: str) -> dict:
        job.mkdir(parents=True)
        (job / "graph.json").write_bytes(self.export(source))
        try:
            self.propose(job, model)
        except check.Refusal as error:
            proof = {"open": str(error)}
        else:
            proof = self.prove(job, model)
        kind, states = self.compare(job, source, model)
        if "open" not in proof and kind != "ok":
            raise RuntimeError(f"no agreement with Spock ({kind})")
        row = dict(source=source.name, model=model, engine=kind, distinct=states, **proof)
        print(json.dumps(row), flush=True)
        return row


if __name__ == "__main__":
    tools = Tools(*(Path(x).resolve() for x in sys.argv[1:6]))
    failed = False
    for index, item in enumerate(sys.argv[6:]):
        entry, name = item.rsplit("::", 1)
        outcome = tools.attempt(tools.out / str(index), Path(entry).resolve(), name)
        failed |= "open" in outcome
    raise SystemExit(failed)
