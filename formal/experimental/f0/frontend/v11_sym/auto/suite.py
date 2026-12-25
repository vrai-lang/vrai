"""The hosted entry of this lane, with the arguments that `../hosted.py` gives every suite.

    python3 -B suite.py BUILD OUT LEAN DUMP WRITER [FILE::MODEL ...]

A hosted job gets the library and one writer, so the other programs are compiled here. Without names the controls run. With
names, whose FILE is from the root of the repository, each is proposed and proved, and OUT/results.tsv says how it ended.
"""
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from native import native  # noqa: E402

ROOT = HERE.parents[5]


def main() -> None:
    build, out, lean, dump, _writer = (Path(x).resolve() for x in sys.argv[1:6])
    out.mkdir(parents=True)
    tools = native(build, out / "native", lean)
    models = [str(ROOT / x) for x in sys.argv[6:]]
    script = "propose.py" if models else "controls.py"
    raise SystemExit(subprocess.run([sys.executable, "-B", HERE / script, build, out / "runs", lean, dump, tools, *models]).returncode)


if __name__ == "__main__":
    main()
