"""Subset guards must respect both operands of a renaming."""
from pathlib import Path
import sys

from controls import engine
from experimental import HERE, Tools, prove


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    source = (HERE / "Selection.spock").read_text()
    for case, guard, expected in [
        ("positive", "self.live <= {s}", "ok"),
        ("right", "{s} <= {s1}", "can't name atoms"),
        ("left", "{s1} <= {s}", "can't name atoms"),
    ]:
        path = out / f"{case}.spock"
        path.write_text(source.replace("let others =", f"require {guard};\n            let others ="))
        engine(spock, path, "select_slot", expected)
        d = out / case
        outcome = prove(tools, d, f"{path}::select_slot", join=True)
        if expected == "ok":
            assert outcome == "joined safe\t4", outcome
        else:
            assert outcome.startswith("refused no derivation"), outcome
            (d / "Counter.lean").write_text("""import Result
import RenameCounter
open F0.V11
theorem asymmetric : ∃ q fs, Rename.read graph model = .ok (q, fs) ∧ ¬ Rename.Laws q fs :=
  Rename.counterexample kernel_rfl%
""")
            tools.run(d, "Counter")
        print(case, outcome, flush=True)


if __name__ == "__main__":
    main()
