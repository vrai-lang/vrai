"""Export the shared-name controls. The engine finds a violation in each UNSAFE source."""
from pathlib import Path
import subprocess
import sys

CASES = Path(__file__).resolve().parent / "cases"
INV = "self.other != Cs"
# Uses of `Cs` whose expected type the linker does not track.
UNTYPED = {
    "method": "self.get() != Cs",
    "call": "copy(self.other) != Cs",
    "binding": "let x = self.get(); x != Cs",
    "branch": "(if true { self.other } else { self.other }) != Cs",
}


def sources() -> dict[str, str]:
    shared = (CASES / "shared.spock").read_text()
    if shared.count(INV) != 1:
        raise ValueError("control drift")
    bodies = dict(UNTYPED, typed=INV, holds="self.other == Cs && self.mine == Cs")
    return {**{name: shared.replace(INV, body) for name, body in bodies.items()},
            "types": (CASES / "types.spock").read_text(),
            "constant": (CASES / "constant.spock").read_text()}


# `typed` and `holds` keep their verdicts. The reader refuses every other source.
REFUSED = [*UNTYPED, "types", "constant"]
UNSAFE = [*REFUSED, "typed"]


def write(out: Path) -> None:
    # A nested directory gives the graph a nonempty root, as in the corpus.
    root = out / "names"
    root.mkdir()
    (root / "labels.spock").write_text((CASES / "labels.spock").read_text())
    for name, text in sources().items():
        (root / f"{name}.spock").write_text(text)


if __name__ == "__main__":
    dump, out = map(Path, sys.argv[1:])
    write(out)
    for name in sources():
        graph = subprocess.check_output([dump, f"names/{name}.spock"], cwd=out)
        (out / f"names/{name}.json").write_bytes(graph)
