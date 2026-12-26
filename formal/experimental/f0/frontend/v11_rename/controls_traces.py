"""Every failure must survive the entire product of permutations."""
from pathlib import Path
import sys

from controls import engine
from experimental import HEADER, HERE, Tools
from filtered import filtered
from traces import traces


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    grid = (HERE / "Pairs.spock").read_text().replace("<= 4", "<= 0")
    plain = out / "plain.spock"
    plain.write_text(grid)
    result = traces(tools, spock, out / "unfiltered", f"{plain}::grid")
    assert result == "replayed violation\t2", result
    print("without constraints", result, flush=True)
    src = grid.replace(
        "symmetry =", "constraints = [Grid::allowed];\n    symmetry ="
    ).replace("    fn small", """    fn allowed(self) -> Bool {
        self.marked.len() <= 1
    }

    fn small""")
    path = out / "failure.spock"
    path.write_text(src)
    d = out / "failure"
    replay = traces(tools, spock, d, f"{path}::grid")
    assert replay == "replayed violation\t2", replay
    print(replay, flush=True)
    path = out / "asymmetric.spock"
    path.write_text(src.replace("self.marked.len() <= 1", "!((r1, c1) in self.marked)"))
    engine(spock, path, "grid", "can't name atoms")
    outcome = traces(tools, spock, out / "asymmetric", f"{path}::grid")
    assert outcome.startswith("refused no derivation"), outcome
    assert "refused constrained or unreadable" in outcome, outcome
    # Ordinary short circuiting never inspects the unequal pair. The
    # whole-domain check encounters a zero divisor on the initial grid.
    late = out / "error.spock"
    late.write_text(src.replace("self.marked.len() <= 1", """!(all x: Row {
            all y: Row { x != y && 1 / self.marked.len() == 0 }
        })"""))
    engine(spock, late, "grid", "division by zero")
    assert filtered(tools, out / "error", f"{late}::grid", join=False) == "conditional"
    # Also exercise the replay independently of the syntactic check.
    (d / "Counter.lean").write_text(f"""import Trace
{HEADER}
def changed : Context := ⟨program% "../asymmetric/graph.json" "grid",
  filters% "../asymmetric/graph.json" "grid"⟩
def groups : List Rename.Factor := filteredFactors% "../asymmetric/graph.json" "grid"

def hidden : Context := ⟨program% "../error/graph.json" "grid",
  filters% "../error/graph.json" "grid"⟩
theorem hiddenTypes : filteredFactors% "../error/graph.json" "grid" = factors := kernel_rfl%
theorem shortCircuit : Rename.allFail hidden factors trace failure = true := kernel_rfl%
theorem wholeDomain : Rename.allFail (Rename.Eager.traceContext hidden) factors trace failure = false :=
  kernel_rfl%

theorem productSize : (Rename.images factors trace).length = 4 := kernel_rfl%
theorem truncated : Rename.allFail context factors trace.tail failure = false := kernel_rfl%
theorem reordered : Rename.allFail context factors trace.reverse failure = false := kernel_rfl%
theorem sameTypes : groups = factors := kernel_rfl%
theorem someStillFail : (Rename.images groups trace).any (fun tr => brokenC changed tr failure) = true :=
  kernel_rfl%
theorem someExcluded : (Rename.images groups trace).any (fun tr => !changed.passes tr) = true :=
  kernel_rfl%
theorem reject : Rename.allFail changed groups trace failure = false := kernel_rfl%
""")
    tools.run(d, "Counter")
    print("truncation, reversal, asymmetric boundary and hidden division by zero refused", flush=True)


if __name__ == "__main__":
    main()
