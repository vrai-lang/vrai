"""Exercise both outcomes of a partial match and both orientations of a unique choice."""
from pathlib import Path
import sys

from controls import engine
from experimental import HERE, Tools, prove


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    source = (HERE / "Selection.spock").read_text().replace("let others =", """let slot: Option<Slot> = if s in self.live { None } else { Some(s) };
            require let Some(v) = slot;
            let target = choose x: Slot { slot == Some(x) };
            require target == v;
            let others =""")
    for case, old, new, result in [
        ("recover", "", "", "ok"),
        ("reverse", "slot == Some(x)", "Some(x) == slot", "ok"),
        ("tie", "slot == Some(x)", "true", "tie"),
        ("named", "target == v", "v == s1", "can't name atoms"),
    ]:
        request = out / f"{case}.spock"
        request.write_text(source.replace(old, new))
        engine(spock, request, "select_slot", result)
        outcome = prove(tools, out / case, f"{request}::select_slot", join=True)
        if result == "ok":
            assert outcome == "joined safe\t13", (case, outcome)
        else:
            assert outcome.startswith("refused"), (case, outcome)
        print(case, outcome, flush=True)


if __name__ == "__main__":
    main()
