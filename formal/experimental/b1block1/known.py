"""Parse a public lexical regression. No lowering and no challenge custody."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

from inputs import capture


def renamed() -> bytes:
    # A transparent transformation of the corpus example, for local testing.
    # Keep both shorthand uses. Shadow a parameter with an argument in scope.
    return (capture.DIE.read_text().replace("model die_hard", "model renamed")
            .replace("fn min(", "fn lower(")
            .replace("impl State", """fn min(big: Int, small: Int) -> Int {
    let big = lower(big, small);
    big
}

impl State""").encode())


def main(install: Path, out: Path, source: str) -> None:
    root = out / "known"
    root.mkdir()
    if source == "renamed":
        payload = renamed()
        name = "renamed.spock"
    else:
        payload = Path(source).read_bytes()
        name = Path(source).name
    (root / name).write_bytes(payload)
    result = subprocess.run([install / "surface_ast_dump", name], cwd=root,
                            capture_output=True, check=True)
    (root / "graph.json").write_bytes(result.stdout)
    print(name, sha256(payload).hexdigest())


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), sys.argv[3])
