"""A recursive call must preserve shapes, including in set iteration."""
from pathlib import Path
import sys

from controls import engine
from experimental import HERE, Tools, prove


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    src = (HERE / "Words.spock").read_text()
    for case, old, new, result in [
        ("words", "", "", "ok"),
        ("argument", "extend(a.push(x)", "extend(a.push(l1)", "can't name atoms"),
        ("element", "w ++ [x]", "w ++ [l1]", "can't name atoms"),
    ]:
        request = out / f"{case}.spock"
        modified = src.replace(old, new)
        assert result == "ok" or modified != src
        request.write_text(modified)
        engine(spock, request, "words_test", result)
        outcome = prove(tools, out / case, f"{request}::words_test", join=True)
        if result == "ok":
            assert outcome == "joined safe\t5", outcome
        else:
            assert outcome.startswith("refused no derivation"), outcome
            d = out / case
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
