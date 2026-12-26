"""An extra setting must stay visible when symmetry is proved."""
from pathlib import Path
import sys

from controls import engine
from eager import compare
from entry import startup
from experimental import HEADER, HERE, Tools
from statement import statement


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    src = (HERE / "Pairs.spock").read_text()
    path = out / "fair.spock"
    path.write_text(src.replace("    symmetry", "    fairness = [weakly_fair(Grid::mark)];\n    symmetry"))
    engine(spock, path, "grid", "ok")
    d = out / "fair"
    state = compare(tools, d, f"{path}::grid")
    result = statement(tools, d, startup(tools, d, state, induction=False), induction=False)
    assert result == "draft startup and eager joined safe\t16, remaining [fairness@5]", result
    (d / "Tampered.lean").write_text(f"""import Covered
{HEADER}
theorem cannotDrop : ¬ Rename.Statement.Claim graph model prior.scope prior.basis names [] := by
  intro h
  have ne : decide (residual = []) = false := kernel_rfl%
  exact of_decide_eq_false ne (Rename.Statement.fixed covered h).2

theorem cannotOmit : ¬ Rename.Statement.Claim graph model prior.scope prior.basis names.tail residual := by
  intro h
  have ne : decide (names = names.tail) = false := kernel_rfl%
  exact of_decide_eq_false ne (Rename.Statement.fixed covered h).1

theorem cannotReorder :
    ¬ Rename.Statement.Claim graph model prior.scope prior.basis names.reverse residual := by
  intro h
  have ne : decide (names = names.reverse) = false := kernel_rfl%
  exact of_decide_eq_false ne (Rename.Statement.fixed covered h).1
""")
    tools.run(d, "Tampered")
    tools.audit(d, "Tampered", "cannotDrop", "Rename.Statement.fixed", "Rename.Statement.cover")
    print(result)
    print("dropping fairness, omitting a factor and reversing the factors refused")


if __name__ == "__main__":
    main()
