"""Test the bind order of a tuple and the second arm of a total action match."""
from pathlib import Path
import sys

from controls import engine
from experimental import HERE, Tools, prove


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    source = (HERE / "Pairs.spock").read_text().replace(
        "type Col;", "type Col;\ntype Edit = | Clear | Insert"
    ).replace("Self { marked: self.marked | {(r, c)} }", """let (row, col) = (r, c);
            let edit = if (row, col) in self.marked { Clear } else { Insert };
            match edit {
                Clear => Self { marked: self.marked - {(row, col)} },
                Insert => Self { marked: self.marked | {(row, col)} },
            }""")
    for case, insert, expected in [
        ("toggle", "Insert => Self", "ok"),
        ("second", "Insert => { require col == c1; Self", "can't name atoms"),
    ]:
        text = source.replace("Insert => Self", insert)
        if case == "second":
            text = text.replace("| {(row, col)} },", "| {(row, col)} } },")
        src = out / f"{case}.spock"
        src.write_text(text)
        engine(spock, src, "grid", expected)
        d = out / case
        outcome = prove(tools, d, f"{src}::grid", join=True)
        if case == "toggle":
            assert outcome == "joined safe\t16", outcome
        else:
            assert "Row 2 true" in outcome and "Col 2 false" in outcome, outcome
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
