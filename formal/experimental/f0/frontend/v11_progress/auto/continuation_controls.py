"""A common fair continuation must serve every clause on the same run."""
import runpy
import sys
from pathlib import Path

import fair


def main() -> None:
    paths = fair.library(sys.argv[1:])
    entry = "formal/experimental/f0/frontend/cli/continuation.spock"
    for slot, (model, claim, detail) in enumerate([
        ("both", "ContinuationStatementV11.Checked", "2 clauses"),
        ("trapped", "open", "no step of next"),
        ("faulty", "open", "stuck: result"),
        # The safety induction can stop first on unreachable negative states.
        ("incompatible", "open", "continuation:"),
    ]):
        result = fair.check(paths, None, slot, f"{entry}::{model}")
        print(model, result.claim, result.detail[:250], flush=True)
        if result.claim != claim or detail not in result.detail:
            raise SystemExit(f"{model}: expected {claim} ({detail}), got {result}")

    # The same clauses with an unrelated omission.
    fixed = runpy.run_path(str(Path(__file__).resolve().parents[1] / "check_controls.py"))
    req = fair.auto["Request"](fair.auto["graph_of"](entry, paths["dump"]), "more")
    row = fair.Standalone(req, "omitted", paths)
    row.verify()
    fixed["need"]("expect@" in row.scope() and "fairness@" in row.scope(), row.scope())
    # The symbolic writer cannot split the divisor. Independently check
    # in the kernel that a real successor of a start faults on a fair action.
    row.module("ReachableFault", f"""import Data
{fixed["HEADER"]}
def reachableFault : Bool :=
  match ContinuationStatementV11.read graph "faulty" with
  | none => false
  | some (_, c) => c.base.starts.any fun v => (c.base.edges v).any fun w =>
      c.fairness.clauses.any fun l => match c.fairness.changes l w with
        | .fault => true
        | _ => false

example : reachableFault = true := kernel_rfl%
""")
    # Use the actual second service certificate on the model without the exit from 2.
    piece = (row.dir / "Serve1p0.lean").read_text()
    fixed["need"]("serveTask context" in piece, piece)
    wrong = piece.replace("serveTask context", 'serveTask (contextStub% "graph.json" "trapped")')
    print(fixed["rejected"](row, 0, "service with a missing exit", wrong), flush=True)

    # This pair has a total Boolean transition, so safety cannot mask
    # failure to serve the two opposing clauses.
    opposed = "formal/experimental/f0/frontend/v11_progress/auto/controls/opposed.spock::opposed"
    result = fair.check(paths, None, 4, opposed)
    fixed["need"](result.claim == "open" and "no step of next" in result.detail, str(result))
    print("opposed", result.claim, result.detail[:250], flush=True)


if __name__ == "__main__":
    main()
