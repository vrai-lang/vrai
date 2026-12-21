"""Export structural helper controls without evaluating or rewriting the graphs."""
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "b1feas"))
from capture import sample, update


def export(install: Path, out: Path) -> None:
    first = "fn first(x: Int, y: Int) -> Int { x }"
    other = "fn other(x: Int, y: Int) -> Int { y }"
    caller = """fn cap(b: Bool) -> Int {
    first(7, if b { 9223372036854775807 - (0 - 1) } else { 2 })
}"""
    for name, second in (("tailFault", other), ("duplicateHelper", first)):
        root = out / name
        root.mkdir()
        source = sample(update("cap(self.x < 1)"), helpers="\n".join([first, second, caller]))
        (root / "probe.spock").write_text(source)
        graph = subprocess.run([install / "surface_ast_dump", "probe.spock"],
                               cwd=root, capture_output=True, check=True).stdout
        (root / "graph.json").write_bytes(graph)


if __name__ == "__main__":
    export(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
