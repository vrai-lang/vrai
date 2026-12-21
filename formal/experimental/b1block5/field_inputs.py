"""Export field controls and the untouched example with its own filename."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "b1feas"))
from capture import DIE


def sample(fields: str, values: str) -> str:
    return f"""struct S {{ {fields} }}
impl S {{
    action init() -> S {{ S {{ {values} }} }}
    action next(self) -> S {{ S {{ ..self, x: self.x }} }}
    fn inv(self) -> Bool {{ self.x == 7 }}
}}
model probe {{ init = S::init; next = S::next; invariants = [S::inv]; }}
"""


def export(install: Path, out: Path) -> None:
    sources = {
        "single": sample("x: Int", "x: 7"),
        "mixed": sample("x: Int, ready: Bool, y: 0..=9", "x: 7, ready: true, y: 2"),
        "permuted": sample("y: 0..=9, x: Int, ready: Bool", "y: 2, x: 7, ready: true"),
        "die_hard": DIE.read_text(),
    }
    for name, source in sources.items():
        root = out / name
        root.mkdir()
        filename = "die_hard.spock" if name == "die_hard" else "probe.spock"
        (root / filename).write_text(source)
        graph = subprocess.run([install / "surface_ast_dump", filename], cwd=root,
                               capture_output=True, check=True).stdout
        (root / "graph.json").write_bytes(graph)


if __name__ == "__main__":
    export(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
