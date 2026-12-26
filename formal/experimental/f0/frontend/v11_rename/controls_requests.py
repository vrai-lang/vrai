"""Refinement expressions are compiled in a table separate from the model."""
from pathlib import Path
import sys

from controls import engine
from eager import compare
from eager_maps import check_requests
from entry import startup
from experimental import HERE, Tools
from statement import statement


def cases() -> list[tuple[str, str, str]]:
    src = (HERE / "Visitors.spock").read_text()
    src = src.replace("    fn checked", """    fn identity(self) -> State { self }
    fn mapped(self) -> State {
        State { divisor: if self.checked() { self.divisor } else { self.divisor + 1 } }
    }
    action begin() -> State {
        let s = State { divisor: 0 };
        require s.checked();
        s
    }
    action step(self) -> State { require self.checked(); self }

    fn checked""")
    src = src.replace("model visitors", """spec target {
    init = State::init;
    next = State::next;
}

model visitors""").replace("invariants = [State::checked];", "refines = [target via State::identity];")
    mapped = src.replace("via State::identity", "via State::mapped")
    safe = mapped.replace("divisor: 0", "divisor: 1")
    late = src.replace("next = State::next", "next = State::step", 1)
    late = late.replace("divisor: 0", "divisor: 1")
    late = late.replace("action next(self) -> State { self }",
                        "action next(self) -> State { State { divisor: 0 } }")
    late = late.replace("require self.checked(); self", "require self.checked(); State { divisor: 0 }")
    return [
        ("late", late, "division by zero"),
        ("safe", safe, "ok"),
        ("map", mapped, "division by zero"),
        ("start", src.replace("init = State::init", "init = State::begin", 1), "division by zero"),
        ("after", src.replace("next = State::next", "next = State::step", 1), "division by zero"),
    ]


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    for name, text, answer in cases():
        src = out / f"{name}.spock"
        src.write_text(text)
        engine(spock, src, "visitors", answer)
        d = out / name
        state = compare(tools, d, f"{src}::visitors")
        result = statement(tools, d, startup(tools, d, state, induction=False), induction=False)
        if name == "late":
            assert result == "draft startup and eager joined safe\t2, remaining []", result
            assert check_requests(tools, d, result) == "refused eager refinement on closure"
            print(name, "refused on closure", flush=True)
            continue
        assert result == "draft startup and eager joined safe\t1, remaining []", result
        stronger = check_requests(tools, d, result)
        expected = f"eager requests and {result}" if answer == "ok" else "refused eager initial refinement"
        assert stronger == expected, (name, stronger)
        print(name, stronger, flush=True)


if __name__ == "__main__":
    main()
