"""Filtered sets may reorder iterations. A sequence comprehension may not."""
from pathlib import Path
import sys

from controls import engine
from experimental import HERE, Tools, prove


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:])
    tools = Tools(lean, build / "lib", dump)
    out.mkdir(parents=True)
    src = (HERE / "Selection.spock").read_text()
    for case, old, new, result in [
        ("filtered", "", "", "ok"),
        ("filter", "x != s", "x != s1", "can't name atoms"),
        ("value", "i == s", "i == s1", "can't name atoms"),
        ("match", "x in self.live,", "x == s1,", "can't name atoms"),
        ("sequence", "self.live.is_empty()", "[x for x in self.live].is_empty()", "this sequence lists"),
    ]:
        request = out / f"{case}.spock"
        modified = src.replace(old, new)
        assert result == "ok" or modified != src
        request.write_text(modified)
        engine(spock, request, "select_slot", result)
        outcome = prove(tools, out / case, f"{request}::select_slot", join=True)
        # Empty or a nonempty subset with one of its members distinguished.
        if result == "ok":
            assert outcome == "joined safe\t13", (case, outcome)
        else:
            assert outcome.startswith("refused"), (case, outcome)
        print(case, outcome, flush=True)


if __name__ == "__main__":
    main()
