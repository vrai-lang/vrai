"""Replay standalone fairness beside the safety proof, without changing its scope."""
import json

from filtered import Budget, Checked, Open, P, prove


class Standalone(Checked):
    def hint(self) -> None:
        if self.found:
            return
        description = self.describe()
        self.row["exclusions"] = ",".join(f"{k}@{i}" for k, i in description["omitted"])
        model = self.request.model
        done = self.ask(Budget(self.policy.safety, self.policy.memory), "progress_writer", "continue",
                        "graph.json", model, "graph.json", model, "cert.json", *self.row["options"].split(),
                        most=self.policy.safety)
        if done.code:
            # Safety logs its own obligations before the failed service check.
            reason = done.killed or self.failure("cert.json.failure") or done.said.rpartition("uncaught exception: ")[2]
            raise Open("continuation", reason)
        self.found = json.loads((self.dir / "cert.json").read_text())

    def joined_data(self, text: str) -> str:
        text = "import StandaloneFair\n" + text
        text += f"""
def declared := standalone% "graph.json" "{self.request.model}"
def fairness := declared.2
def rule := ContinuationStatementV11.shapeOnly hint
"""
        for i in range(len(self.clauses())):
            text += f'def serve{i} : Track {P}.Serve := sym% "cert.json" "serve{i}"\n'
        return text

    def progress(self) -> None:
        self.modules = ["Proof"]
        service = ".nil"
        for i, clause in reversed(list(enumerate(self.clauses()))):
            checked = self.done(f"serve{i}", f"serveTask context rule fairness {clause}")
            service = f"(.cons serve{i} {checked} {service})"
        self.module("Settled", f"""{self.imports()}{prove["HEADER"]}
theorem reading (p : Context) (load : readC graph model = .ok p) :
    ContinuationStatementV11.read graph model =
      some (declared.1, ⟨⟨⟨p, p.base, none, []⟩, [], []⟩, fairness, [], []⟩) := by
  have base := readR_free (refineFree_sound kernel_rfl%) (readS_free (stepFree_sound kernel_rfl%) load) .finite
  unfold ContinuationStatementV11.read
  rw [base] <;> rfl

theorem served : Progress.Serves context rule fairness fairness.clauses := {service}

theorem settled : ∃ x, ContinuationStatementV11.read graph model = some (declared.1, x) ∧
    ContinuationStatementV11.Checked x :=
  ContinuationStatementV11.symbolic hint around same_scope starts steps reading kernel_rfl% served
""")
        self.module("SettledAudit", f"""import Settled
import SymAudit
{prove["HEADER"]}
example : graph = (inputGraph% "graph.json") := rfl
example : model = "{self.request.model}" := rfl
example : declared.1.isEmpty = false := kernel_rfl%
example : ∃ x, ContinuationStatementV11.read graph model = some (declared.1, x) ∧
    ContinuationStatementV11.Checked x := _root_.settled
#print axioms settled
#eval auditSym `settled [``ContinuationStatementV11.read, ``ContinuationStatementV11.symbolic,
  ``Progress.serves, ``Progress.served_sound, ``Progress.serves_sound] "settled"
""")
