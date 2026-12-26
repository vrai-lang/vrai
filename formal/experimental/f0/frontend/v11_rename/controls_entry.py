"""Load-time quantifiers must also visit the other visitor."""
from pathlib import Path
import sys

from controls import engine
from eager import compare
from entry import startup
from experimental import HERE, Tools


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    src = (HERE / "Visitors.spock").read_text()
    test = src[src.index("!(all"):src.index("\n    }\n}")]
    plain = src.replace(test, "self.divisor == 0")
    guard = test.replace("self.divisor", "0")
    init = plain.replace("State { divisor: 0 }", f"require {guard}; State {{ divisor: 0 }}")
    assume = plain.replace("struct State", f"fn ready() -> Bool {{ {guard} }}\n\nstruct State")
    assume = assume.replace("    init =", "    assumptions = [ready];\n    init =")
    const = plain.replace("struct State", "const CHECK: Bool;\n\nstruct State")
    const = const.replace("    init =", f"    const CHECK = {guard};\n    init =")
    const = const.replace("self.divisor == 0", "CHECK && self.divisor == 0")
    valid = const.replace("1 / 0", "1 / DEN").replace("const CHECK: Bool;", "const CHECK: Bool;\nconst DEN: Int = 1;")
    for case, text, answer in [
        ("valid", valid, "ok"),
        ("init", init, "division by zero"),
        ("assume", assume, "division by zero"),
        ("constant", const, "division by zero"),
    ]:
        path = out / f"{case}.spock"
        path.write_text(text)
        engine(spock, path, "visitors", answer)
        d = out / case
        state = compare(tools, d, f"{path}::visitors")
        assert state == "eager joined safe\t1", state
        result = startup(tools, d, state, induction=False)
        expected = f"startup and {state}" if answer == "ok" else "refused eager startup"
        assert result == expected, (case, result)
        print(case, result, flush=True)


if __name__ == "__main__":
    main()
