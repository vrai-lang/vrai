"""The ordinary graph law alone can miss an error in a symmetric loop."""
from pathlib import Path
import sys

from controls import engine
from eager import compare
from experimental import HERE, Tools


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    source = (HERE / "Visitors.spock").read_text()
    exists = source.replace("!(all", "(exists").replace("all y", "exists y").replace("!= y &&", "== y ||")
    for case, text, answer in [
        ("safe", source.replace("divisor: 0", "divisor: 1"), "ok"),
        ("all", source, "division by zero"),
        ("exists", exists, "division by zero"),
    ]:
        path = out / f"{case}.spock"
        path.write_text(text)
        engine(spock, path, "visitors", answer)
        d = out / case
        result = compare(tools, d, f"{path}::visitors")
        if answer == "ok":
            assert result == "eager joined safe\t1", result
        else:
            assert result == "refused eager evaluation", result
            (d / "Difference.lean").write_text("""import Joined
import RenameEager
open F0.V11

def start := program.starts.headD default
theorem different : program.Safe ∧ ¬ (Rename.Eager.program program).Safe := by
  refine ⟨closed_safe (all := t) kernel_rfl% c, ?_⟩
  intro h
  have m : mem start (Rename.Eager.program program).starts = true := kernel_rfl%
  have ok := h start (.start (mem_iff.mp m))
  have err : (Rename.Eager.program program).diagnostic start =
      .ok (some (.predicateFault 0)) := kernel_rfl%
  rw [err] at ok
  cases ok
""")
            tools.run(d, "Difference")
        print(case, result, flush=True)


if __name__ == "__main__":
    main()
